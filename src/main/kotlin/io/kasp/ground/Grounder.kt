package io.kasp.ground

import arrow.core.NonEmptyList
import arrow.core.raise.Raise
import io.kasp.KaspError
import io.kasp.syntax.AggFunction
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Head
import io.kasp.syntax.Literal
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Signature
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.cartesian
import io.kasp.syntax.collectBindable
import io.kasp.syntax.collectVariables
import io.kasp.syntax.evaluate
import io.kasp.syntax.expand
import io.kasp.syntax.guardVariables
import io.kasp.syntax.hasInterval
import io.kasp.syntax.variables
import io.kasp.util.IntList
import java.util.BitSet

/** Upper bound on the number of candidate values of an assignment aggregate like `N = #sum{...}`. */
private const val MAX_AGGREGATE_VALUES = 100_000

/**
 * Bottom-up grounder.
 *
 * Predicates are processed component by component (strongly connected components of the
 * predicate dependency graph, dependencies first). Inside a component rules are instantiated
 * semi-naively against the set of *possible* atoms. Atoms derived by rules whose body is
 * already known to be true are *certain* (facts), so stratified programs are fully evaluated
 * here and the solver only sees the genuinely non-deterministic part.
 */
internal class Grounder private constructor(private val raise: Raise<KaspError>) {

    companion object {
        fun Raise<KaspError>.ground(program: Program, facts: Collection<Atom> = emptyList()): GroundProgram =
            Grounder(this).run(program, facts)
    }

    // ---- atom table --------------------------------------------------------------------------
    private val atomIds = HashMap<Atom, Int>()
    private val atomList = ArrayList<Atom>()
    private val certain = BitSet()
    private val possible = BitSet()
    private val relations = HashMap<Signature, Relation>()

    /** Head signatures whose extension is not final yet. */
    private val pending = HashSet<Signature>()

    // ---- output ------------------------------------------------------------------------------
    private val groundRules = LinkedHashSet<GRule>()
    private val groundWeak = LinkedHashSet<GWeak>()
    private var inconsistent = false

    // ---- per-instantiation state -------------------------------------------------------------
    private var delta: Map<Signature, IntRange> = emptyMap()
    private val aggResults = HashMap<Int, AggResult>()

    private fun intern(atom: Atom): Int = atomIds.getOrPut(atom) {
        atomList += atom
        atomList.size - 1
    }

    private fun addPossible(atom: Atom): Int {
        val id = intern(atom)
        if (!possible[id]) {
            possible.set(id)
            relations.getOrPut(atom.signature) { Relation() }.add(atom)
        }
        return id
    }

    private fun isComplete(sig: Signature): Boolean = sig !in pending

    // ==========================================================================================
    // Driver
    // ==========================================================================================

    private fun run(program: Program, facts: Collection<Atom>): GroundProgram {
        for (f in facts) certain.set(addPossible(f))

        val infos = compileAll(program.statements.filter { it !is ShowDirective })
        val (defining, checking) = infos.partition { (it.statement as? Rule)?.head != null }

        val components = dependencyOrder(defining)
        defining.forEach { pending += it.headSignatures }

        for (component in components) {
            val rules = defining.filter { info -> info.headSignatures.any { it in component } }
            checkAggregateStratification(rules, component)
            for (r in rules) {
                r.recursive = r.body.indices.filter { i ->
                    val l = r.body[i]
                    l is AtomLiteral && !l.negated && l.atom.signature in component
                }
            }
            groundComponent(component, rules)
            pending -= component
        }
        for (info in checking) instantiate(info, -1)

        return finish(program.statements.filterIsInstance<ShowDirective>())
    }

    private fun groundComponent(component: Set<Signature>, rules: List<RuleInfo>) {
        fun sizes() = component.associateWith { relations[it]?.size ?: 0 }
        var previous = sizes()
        delta = emptyMap()
        for (r in rules) instantiate(r, -1)
        while (true) {
            val now = sizes()
            if (now == previous) break
            delta = component.associateWith { (previous[it] ?: 0) until (now[it] ?: 0) }
            for (r in rules) for (i in r.recursive) {
                val sig = (r.body[i] as AtomLiteral).atom.signature
                if (!delta.getValue(sig).isEmpty()) instantiate(r, i)
            }
            previous = now
        }
        delta = emptyMap()
    }

    /** Topologically sorted strongly connected components (dependencies first), iterative Tarjan. */
    private fun dependencyOrder(rules: List<RuleInfo>): List<Set<Signature>> {
        val edges = LinkedHashMap<Signature, MutableSet<Signature>>()
        for (r in rules) for (h in r.headSignatures) {
            edges.getOrPut(h) { LinkedHashSet() } += r.bodySignatures
            // Atoms of one disjunctive/choice head depend on each other's rules only via bodies.
        }
        val nodes = LinkedHashSet<Signature>().apply {
            addAll(edges.keys); edges.values.forEach { addAll(it) }
        }.toList()
        val index = HashMap<Signature, Int>()
        val low = HashMap<Signature, Int>()
        val onStack = HashSet<Signature>()
        val stack = ArrayDeque<Signature>()
        val result = ArrayList<Set<Signature>>()
        var counter = 0

        for (root in nodes) {
            if (root in index) continue
            val work = ArrayDeque<Pair<Signature, Iterator<Signature>>>()
            index[root] = counter; low[root] = counter; counter++
            stack.addLast(root); onStack += root
            work.addLast(root to (edges[root] ?: emptySet<Signature>()).iterator())
            while (work.isNotEmpty()) {
                val top = work.last()
                val v = top.first
                val it = top.second
                if (it.hasNext()) {
                    val w = it.next()
                    if (w !in index) {
                        index[w] = counter; low[w] = counter; counter++
                        stack.addLast(w); onStack += w
                        work.addLast(w to (edges[w] ?: emptySet<Signature>()).iterator())
                    } else if (w in onStack) {
                        low[v] = minOf(low.getValue(v), index.getValue(w))
                    }
                } else {
                    work.removeLast()
                    if (work.isNotEmpty()) {
                        val parent = work.last().first
                        low[parent] = minOf(low.getValue(parent), low.getValue(v))
                    }
                    if (low[v] == index[v]) {
                        val comp = LinkedHashSet<Signature>()
                        while (true) {
                            val w = stack.removeLast()
                            onStack -= w
                            comp += w
                            if (w == v) break
                        }
                        result += comp
                    }
                }
            }
        }
        return result
    }

    private fun checkAggregateStratification(rules: List<RuleInfo>, component: Set<Signature>) {
        for (r in rules) for (l in r.body) {
            if (l !is AggregateLiteral) continue
            for (e in l.aggregate.elements) for (c in e.condition) {
                if (c is AtomLiteral && c.atom.signature in component) {
                    raise.raise(
                        KaspError.GroundingError(
                            "recursion through aggregate is not supported (${c.atom.signature} in rule: ${r.text})",
                        ),
                    )
                }
            }
        }
    }

    // ==========================================================================================
    // Rule compilation and safety
    // ==========================================================================================

    private inner class RuleInfo(val statement: Statement) {
        val head: Head? = (statement as? Rule)?.head
        val body: List<Literal> = when (statement) {
            is Rule -> statement.body
            is WeakConstraint -> statement.body
            is ShowDirective -> emptyList()
        }
        val text: String = statement.toString()

        val headSignatures: Set<Signature> = when (val h = head) {
            is Disjunction -> h.atoms.map { it.signature }.toSet()
            is Choice -> h.elements.map { it.atom.signature }.toSet()
            null -> emptySet()
        }

        val bodySignatures: Set<Signature> = buildSet {
            fun lits(ls: List<Literal>) {
                for (l in ls) when (l) {
                    is AtomLiteral -> add(l.atom.signature)
                    is Comparison -> Unit
                    is AggregateLiteral -> l.aggregate.elements.forEach { lits(it.condition) }
                }
            }
            lits(body)
            if (head is Choice) head.elements.forEach { lits(it.condition) }
        }

        /** Global variables of each aggregate literal (by body index). */
        val aggregateGlobals: Map<Int, Set<String>> = buildMap {
            val outside = HashSet<String>()
            head?.let { h ->
                when (h) {
                    is Disjunction -> h.atoms.forEach { outside += it.variables() }
                    is Choice -> h.elements.forEach { e -> outside += e.atom.variables(); e.condition.forEach { outside += it.variables() } }
                }
            }
            if (statement is WeakConstraint) {
                statement.weight.collectVariables(outside)
                statement.level.collectVariables(outside)
                statement.terms.forEach { it.collectVariables(outside) }
            }
            for (l in body) when (l) {
                is AggregateLiteral -> outside += l.aggregate.guardVariables()
                else -> outside += l.variables()
            }
            body.forEachIndexed { i, l ->
                if (l is AggregateLiteral) put(i, (l.aggregate.variables() intersect outside) + l.aggregate.guardVariables())
            }
        }

        val plans = HashMap<Int, List<Step>>()
        var boundByBody: Set<String> = emptySet()
        val aggregatePlans = HashMap<Pair<Int, Int>, List<Step>>()
        val choicePlans = HashMap<Int, List<Step>>()
        var recursive: List<Int> = emptyList()

        fun plan(deltaIndex: Int): List<Step> = plans.getOrPut(deltaIndex) {
            // Safety was established at compile time, so this cannot fail.
            planLiterals(this, body.withIndex().toList(), emptySet(), deltaIndex).steps
        }
    }

    private fun compileAll(statements: List<Statement>): List<RuleInfo> {
        val errors = ArrayList<KaspError>()
        val infos = statements.map { st ->
            val info = RuleInfo(st)
            compile(info)?.let { errors += it }
            info
        }
        if (errors.isNotEmpty()) {
            raise.raise(if (errors.size == 1) errors.single() else KaspError.Many(NonEmptyList(errors.first(), errors.drop(1))))
        }
        return infos
    }

    /** Builds the evaluation plans of a rule; returns an error if the rule is unsafe or unsupported. */
    private fun compile(info: RuleInfo): KaspError? {
        for (l in info.body) {
            if (l is AtomLiteral && (l.atom.isNamed || l.atom.isNavigation)) {
                return KaspError.UnknownSchema(l.atom.toString())
            }
            if (l is AtomLiteral && l.atom.args.any { it.hasInterval() }) {
                return KaspError.GroundingError("intervals are only allowed in heads and assignments: ${info.text}")
            }
        }
        val main = runCatchingPlan { planLiterals(info, info.body.withIndex().toList(), emptySet(), -1) }
        if (main is PlanOutcome.Failed) return KaspError.UnsafeRule(info.text, main.unbound)
        val bound = (main as PlanOutcome.Ok).result.bound
        info.plans[-1] = main.result.steps
        info.boundByBody = bound

        val required = HashSet<String>()
        when (val h = info.head) {
            is Disjunction -> h.atoms.forEach { required += it.variables() }
            is Choice -> {
                listOfNotNull(h.lower, h.upper).forEach { it.term.collectVariables(required) }
                h.elements.forEachIndexed { i, e ->
                    val sub = runCatchingPlan { planLiterals(info, e.condition.withIndex().toList(), bound, -1) }
                    if (sub is PlanOutcome.Failed) return KaspError.UnsafeRule(info.text, sub.unbound)
                    val r = (sub as PlanOutcome.Ok).result
                    info.choicePlans[i] = r.steps
                    val missing = e.atom.variables() - r.bound
                    if (missing.isNotEmpty()) return KaspError.UnsafeRule(info.text, missing)
                }
            }
            null -> Unit
        }
        if (info.statement is WeakConstraint) {
            info.statement.weight.collectVariables(required)
            info.statement.level.collectVariables(required)
            info.statement.terms.forEach { it.collectVariables(required) }
        }
        val missing = required - bound
        if (missing.isNotEmpty()) return KaspError.UnsafeRule(info.text, missing)

        info.body.forEachIndexed { i, l ->
            if (l !is AggregateLiteral) return@forEachIndexed
            if (l.aggregate.lower == null && l.aggregate.upper == null) {
                return KaspError.GroundingError("aggregate without comparison: ${info.text}")
            }
            val globals = info.aggregateGlobals.getValue(i)
            l.aggregate.elements.forEachIndexed { j, e ->
                if (e.condition.any { it is AggregateLiteral }) {
                    return KaspError.GroundingError("nested aggregates are not supported: ${info.text}")
                }
                val sub = runCatchingPlan { planLiterals(info, e.condition.withIndex().toList(), globals, -1) }
                if (sub is PlanOutcome.Failed) return KaspError.UnsafeRule(info.text, sub.unbound)
                val r = (sub as PlanOutcome.Ok).result
                info.aggregatePlans[i to j] = r.steps
                val loose = e.terms.flatMap { it.variables() }.toSet() - r.bound
                if (loose.isNotEmpty()) return KaspError.UnsafeRule(info.text, loose)
            }
        }
        return null
    }

    // ==========================================================================================
    // Planning: choose an evaluation order binding every variable
    // ==========================================================================================

    private sealed interface Step
    private class Match(val atom: Atom, val delta: Boolean, val argVars: List<Set<String>>, val arithmetic: BooleanArray) : Step
    private class Filter(val comparison: Comparison) : Step
    private class Assign(val variable: String, val term: Term) : Step
    private class AggAssign(val index: Int, val literal: AggregateLiteral, val variable: String) : Step

    private class PlanResult(val steps: List<Step>, val bound: Set<String>)
    private sealed interface PlanOutcome {
        class Ok(val result: PlanResult) : PlanOutcome
        class Failed(val unbound: Set<String>) : PlanOutcome
    }

    private class PlanFailure(val unbound: Set<String>) : Exception(null, null, false, false)

    private inline fun runCatchingPlan(block: () -> PlanResult): PlanOutcome = try {
        PlanOutcome.Ok(block())
    } catch (e: PlanFailure) {
        PlanOutcome.Failed(e.unbound)
    }

    private fun containsArithmetic(t: Term): Boolean = when (t) {
        is Term.BinOp, is Term.Minus, is Term.Interval -> true
        is Term.Fn -> t.args.any { containsArithmetic(it) }
        else -> false
    }

    /** The variable assigned by `X = #agg{...}` (or `#agg{...} = X`), if this literal is one. */
    private fun assignedVariable(l: AggregateLiteral, bound: Set<String>): String? {
        if (l.negated) return null
        for (g in listOfNotNull(l.aggregate.lower, l.aggregate.upper)) {
            val t = g.term
            if (g.op == CmpOp.EQ && t is Term.Var && t.name !in bound) return t.name
        }
        return null
    }

    private fun planLiterals(
        info: RuleInfo,
        literals: List<IndexedValue<Literal>>,
        initiallyBound: Set<String>,
        deltaIndex: Int,
    ): PlanResult {
        val bound = initiallyBound.toMutableSet()
        val steps = ArrayList<Step>()
        val todo = literals.toMutableList()

        while (todo.isNotEmpty()) {
            var progressed = false
            val iterator = todo.iterator()
            while (iterator.hasNext()) {
                val (i, l) = iterator.next()
                when (l) {
                    is Comparison -> {
                        val lv = l.left.variables()
                        val rv = l.right.variables()
                        when {
                            bound.containsAll(lv) && bound.containsAll(rv) -> {
                                steps += Filter(l)
                            }
                            l.op == CmpOp.EQ && l.left is Term.Var && l.left.name !in bound && bound.containsAll(rv) -> {
                                steps += Assign(l.left.name, l.right); bound += l.left.name
                            }
                            l.op == CmpOp.EQ && l.right is Term.Var && l.right.name !in bound && bound.containsAll(lv) -> {
                                steps += Assign(l.right.name, l.left); bound += l.right.name
                            }
                            else -> continue
                        }
                        iterator.remove(); progressed = true
                    }
                    is AtomLiteral -> if (l.negated && bound.containsAll(l.atom.variables())) {
                        iterator.remove(); progressed = true
                    }
                    is AggregateLiteral -> {
                        val globals = info.aggregateGlobals[i] ?: l.aggregate.variables()
                        val v = assignedVariable(l, bound)
                        if (v != null && bound.containsAll(globals - v)) {
                            steps += AggAssign(i, l, v); bound += v
                            iterator.remove(); progressed = true
                        } else if (v == null && bound.containsAll(globals)) {
                            iterator.remove(); progressed = true
                        }
                    }
                }
            }
            if (progressed) continue

            // Pick the next positive atom to match.
            var best: IndexedValue<Literal>? = null
            var bestScore = Int.MIN_VALUE
            for (candidate in todo) {
                val l = candidate.value
                if (l !is AtomLiteral || l.negated) continue
                val provides = HashSet<String>()
                val needs = HashSet<String>()
                for (a in l.atom.args) {
                    if (containsArithmetic(a)) a.collectVariables(needs) else a.collectBindable(provides)
                }
                if (!(bound + provides).containsAll(needs)) continue
                val groundArgs = l.atom.args.count { bound.containsAll(it.variables()) }
                val score = (if (candidate.index == deltaIndex) 1_000_000 else 0) + groundArgs * 100 - (provides - bound).size
                if (score > bestScore) {
                    best = candidate; bestScore = score
                }
            }
            if (best == null) {
                val unbound = todo.flatMap { it.value.variables() }.toSet() - bound
                throw PlanFailure(unbound.ifEmpty { setOf("?") })
            }
            val atom = (best.value as AtomLiteral).atom
            steps += Match(
                atom,
                best.index == deltaIndex,
                atom.args.map { it.variables() },
                BooleanArray(atom.args.size) { containsArithmetic(atom.args[it]) },
            )
            atom.args.forEach { if (!containsArithmetic(it)) it.collectBindable(bound) }
            todo.remove(best)
        }
        return PlanResult(steps, bound)
    }

    // ==========================================================================================
    // Instantiation
    // ==========================================================================================

    private fun instantiate(info: RuleInfo, deltaIndex: Int) {
        val steps = info.plan(deltaIndex)
        currentInfo = info
        aggResults.clear()
        execute(steps, 0, HashMap()) { b -> emit(info, b) }
    }

    private fun execute(steps: List<Step>, i: Int, b: HashMap<String, Term>, leaf: (HashMap<String, Term>) -> Unit) {
        if (i == steps.size) {
            leaf(b); return
        }
        when (val s = steps[i]) {
            is Match -> match(s, b) { execute(steps, i + 1, b, leaf) }
            is Filter -> if (holds(s.comparison, b)) execute(steps, i + 1, b, leaf)
            is Assign -> for (v in s.term.expand(b)) {
                b[s.variable] = v
                execute(steps, i + 1, b, leaf)
                b.remove(s.variable)
            }
            is AggAssign -> {
                val elements = groundAggregateElements(currentInfo!!, s.index, s.literal, b)
                val other = guardsOf(s.literal, b, skipVariable = s.variable) ?: return
                for (v in candidateValues(s.literal.aggregate.function, elements)) {
                    b[s.variable] = v
                    val result = decide(s.literal.aggregate.function, elements, other + GGuard(CmpOp.EQ, v))
                    if (result != AggResult.False) {
                        aggResults[s.index] = result
                        execute(steps, i + 1, b, leaf)
                        aggResults.remove(s.index)
                    }
                    b.remove(s.variable)
                }
            }
        }
    }

    private var currentInfo: RuleInfo? = null

    private fun holds(c: Comparison, b: Map<String, Term>): Boolean {
        if (c.op == CmpOp.EQ && (c.left.hasInterval() || c.right.hasInterval())) {
            val rs = c.right.expand(b).toSet()
            return c.left.expand(b).any { it in rs }
        }
        val l = c.left.evaluate(b) ?: return false
        val r = c.right.evaluate(b) ?: return false
        return c.op.holds(TermOrder.compare(l, r))
    }

    private fun match(s: Match, b: HashMap<String, Term>, k: () -> Unit) {
        val atom = s.atom
        val rel = relations[atom.signature] ?: return
        var mask = 0L
        val key = ArrayList<Term>()
        if (atom.args.size < 64) {
            for (i in atom.args.indices) {
                if (b.keys.containsAll(s.argVars[i])) {
                    key += atom.args[i].evaluate(b) ?: return
                    mask = mask or (1L shl i)
                }
            }
        }
        val range = if (s.delta) delta[atom.signature] ?: return else 0 until rel.size
        val trail = ArrayList<String>()
        fun attempt(ground: Atom) {
            if (unifyArgs(s, ground, b, trail)) k()
            for (v in trail) b.remove(v)
            trail.clear()
        }
        if (mask == 0L) {
            val end = minOf(range.last + 1, rel.size)
            for (p in range.first until end) attempt(rel.atoms[p])
        } else {
            val hits = rel.lookup(mask, key) ?: return
            val n = hits.size
            for (j in 0 until n) {
                val p = hits[j]
                if (p in range) attempt(rel.atoms[p])
            }
        }
    }

    private fun unifyArgs(s: Match, ground: Atom, b: HashMap<String, Term>, trail: MutableList<String>): Boolean {
        val args = s.atom.args
        for (i in args.indices) if (!s.arithmetic[i] && !unify(args[i], ground.args[i], b, trail)) return false
        for (i in args.indices) if (s.arithmetic[i] && args[i].evaluate(b) != ground.args[i]) return false
        return true
    }

    private fun unify(p: Term, g: Term, b: HashMap<String, Term>, trail: MutableList<String>): Boolean = when (p) {
        is Term.Var -> {
            val cur = b[p.name]
            if (cur == null) {
                b[p.name] = g; trail += p.name; true
            } else {
                cur == g
            }
        }
        is Term.Fn -> g is Term.Fn && g.name == p.name && g.args.size == p.args.size &&
            p.args.indices.all { unify(p.args[it], g.args[it], b, trail) }
        is Term.BinOp, is Term.Minus -> p.evaluate(b) == g
        else -> p == g
    }

    private fun instantiateAtom(a: Atom, b: Map<String, Term>): Atom? {
        val args = ArrayList<Term>(a.args.size)
        for (t in a.args) args += t.evaluate(b) ?: return null
        return Atom(a.predicate, args)
    }

    private fun expandAtom(a: Atom, b: Map<String, Term>): List<Atom> =
        if (a.args.none { it.hasInterval() }) {
            listOfNotNull(instantiateAtom(a, b))
        } else {
            cartesian(a.args.map { it.expand(b) }).map { Atom(a.predicate, it) }
        }

    // ---- emission ----------------------------------------------------------------------------

    private fun emit(info: RuleInfo, b: HashMap<String, Term>) {
        currentInfo = info
        val body = groundBody(info, info.body, b) ?: return
        when (val st = info.statement) {
            is WeakConstraint -> {
                val weight = st.weight.evaluate(b) as? Term.Num
                    ?: raise.raise(KaspError.GroundingError("weight of weak constraint is not an integer: ${info.text}"))
                val level = st.level.evaluate(b) as? Term.Num
                    ?: raise.raise(KaspError.GroundingError("level of weak constraint is not an integer: ${info.text}"))
                val key = st.terms.map { it.evaluate(b) ?: return }
                groundWeak += GWeak(body, weight.value, level.value, key)
            }
            is Rule -> when (val h = st.head) {
                null -> if (body.isEmpty) inconsistent = true else groundRules += GRule(HeadKind.CONSTRAINT, emptyList(), body)
                is Disjunction -> emitDisjunction(h, body, b)
                is Choice -> emitChoice(info, h, body, b)
            }
            is ShowDirective -> Unit
        }
    }

    private fun emitDisjunction(h: Disjunction, body: GBody, b: Map<String, Term>) {
        if (h.atoms.size == 1) {
            for (g in expandAtom(h.atoms.single(), b)) addNormal(g, body)
            return
        }
        val heads = h.atoms.flatMap { expandAtom(it, b) }.distinct()
        if (heads.isEmpty()) return
        if (heads.size == 1) {
            addNormal(heads.single(), body); return
        }
        val ids = heads.map { intern(it) }
        if (ids.any { certain[it] }) return
        heads.forEach { addPossible(it) }
        groundRules += GRule(HeadKind.DISJUNCTIVE, ids.sorted(), body)
    }

    private fun addNormal(atom: Atom, body: GBody) {
        if (body.isEmpty) {
            certain.set(addPossible(atom))
        } else {
            val id = intern(atom)
            if (certain[id]) return
            addPossible(atom)
            groundRules += GRule(HeadKind.DISJUNCTIVE, listOf(id), body)
        }
    }

    private fun emitChoice(info: RuleInfo, h: Choice, body: GBody, b: HashMap<String, Term>) {
        h.elements.forEachIndexed { i, e ->
            execute(info.choicePlans.getValue(i), 0, b) { bb ->
                val cond = groundBody(info, e.condition, bb) ?: return@execute
                val full = body + cond
                for (g in expandAtom(e.atom, bb)) {
                    val id = intern(g)
                    if (certain[id]) continue
                    addPossible(g)
                    groundRules += GRule(HeadKind.CHOICE, listOf(id), full)
                }
            }
        }
    }

    /** Grounds and simplifies a conjunction; `null` means it is certainly false. */
    private fun groundBody(info: RuleInfo, literals: List<Literal>, b: HashMap<String, Term>): GBody? {
        val pos = ArrayList<Int>()
        val neg = ArrayList<Int>()
        val aggs = ArrayList<GAggLit>()
        literals.forEachIndexed { i, l ->
            when (l) {
                is AtomLiteral -> {
                    val g = instantiateAtom(l.atom, b) ?: return null
                    if (!l.negated) {
                        val id = atomIds[g] ?: return null
                        if (!certain[id]) pos += id
                    } else {
                        val id = atomIds[g]
                        if (id != null && certain[id]) return null
                        if ((id == null || !possible[id]) && isComplete(g.signature)) return@forEachIndexed
                        neg += intern(g)
                    }
                }
                is Comparison -> Unit // handled by the plan
                is AggregateLiteral -> {
                    val result = aggResults[i] ?: run {
                        val elements = groundAggregateElements(info, i, l, b)
                        val guards = guardsOf(l, b, skipVariable = null) ?: return null
                        decide(l.aggregate.function, elements, guards)
                    }
                    when (result) {
                        AggResult.True -> if (l.negated) return null
                        AggResult.False -> if (!l.negated) return null
                        is AggResult.Keep -> aggs += GAggLit(result.aggregate, l.negated)
                    }
                }
            }
        }
        return GBody(pos.distinct().sorted(), neg.distinct().sorted(), aggs.distinct())
    }

    // ==========================================================================================
    // Aggregates
    // ==========================================================================================

    private sealed interface AggResult {
        data object True : AggResult
        data object False : AggResult
        data class Keep(val aggregate: GAggregate) : AggResult
    }

    private fun groundAggregateElements(info: RuleInfo, index: Int, l: AggregateLiteral, b: HashMap<String, Term>): List<GAggElement> {
        val out = LinkedHashSet<GAggElement>()
        l.aggregate.elements.forEachIndexed { j, e ->
            execute(info.aggregatePlans.getValue(index to j), 0, b) { bb ->
                val tuple = e.terms.map { it.evaluate(bb) ?: return@execute }
                val cond = groundBody(info, e.condition, bb) ?: return@execute
                out += GAggElement(tuple, cond.pos, cond.neg)
            }
        }
        val usable = when (l.aggregate.function) {
            AggFunction.COUNT -> out.toList()
            else -> out.filter { it.tuple.firstOrNull() is Term.Num }
        }
        return usable
    }

    /** Evaluates the guards as `AGG op value`; `null` if a guard term is undefined. */
    private fun guardsOf(l: AggregateLiteral, b: Map<String, Term>, skipVariable: String?): List<GGuard>? {
        val out = ArrayList<GGuard>()
        l.aggregate.lower?.let { g ->
            if (!(skipVariable != null && g.term == Term.Var(skipVariable))) {
                out += GGuard(g.op.flip(), g.term.evaluate(b) ?: return null)
            }
        }
        l.aggregate.upper?.let { g ->
            if (!(skipVariable != null && g.term == Term.Var(skipVariable))) {
                out += GGuard(g.op, g.term.evaluate(b) ?: return null)
            }
        }
        return out
    }

    private fun weight(e: GAggElement): Long = (e.tuple.first() as Term.Num).value

    private fun exactValue(fn: AggFunction, tuples: Collection<GAggElement>): Term {
        val distinct = tuples.map { it.tuple }.distinct()
        return when (fn) {
            AggFunction.COUNT -> Term.Num(distinct.size.toLong())
            AggFunction.SUM -> Term.Num(distinct.sumOf { (it.first() as Term.Num).value })
            AggFunction.MIN -> distinct.minOfOrNull { (it.first() as Term.Num).value }?.let(Term::Num) ?: Term.Sup
            AggFunction.MAX -> distinct.maxOfOrNull { (it.first() as Term.Num).value }?.let(Term::Num) ?: Term.Inf
        }
    }

    private fun decide(fn: AggFunction, elements: List<GAggElement>, guards: List<GGuard>): AggResult {
        val effective = ArrayList<GGuard>()
        for (g in guards) {
            val v = g.value
            val numericValueOnly = fn == AggFunction.COUNT || fn == AggFunction.SUM
            if (v !is Term.Num && (numericValueOnly || (v != Term.Inf && v != Term.Sup))) {
                if (!numericValueOnly) {
                    raise.raise(KaspError.GroundingError("unsupported comparison of ${fn.symbol} with non-integer $v"))
                }
                // The aggregate value is an integer; its order w.r.t. a non-integer is fixed.
                if (!g.op.holds(TermOrder.compare(Term.Num(0), v))) return AggResult.False
                continue
            }
            effective += g
        }
        if (elements.all { it.isUnconditional }) {
            val value = exactValue(fn, elements)
            return if (effective.all { it.op.holds(TermOrder.compare(value, it.value)) }) AggResult.True else AggResult.False
        }
        if (effective.isEmpty()) return AggResult.True
        return AggResult.Keep(GAggregate(fn, elements, effective))
    }

    private fun candidateValues(fn: AggFunction, elements: List<GAggElement>): List<Term> {
        if (elements.all { it.isUnconditional }) return listOf(exactValue(fn, elements))
        val byTuple = elements.groupBy { it.tuple }
        val certainTuples = byTuple.filterValues { es -> es.any { it.isUnconditional } }.keys
        val uncertainTuples = byTuple.keys - certainTuples
        fun w(t: List<Term>) = (t.first() as Term.Num).value
        return when (fn) {
            AggFunction.COUNT -> (certainTuples.size..byTuple.size).map { Term.Num(it.toLong()) }
            AggFunction.SUM -> {
                var sums = hashSetOf(certainTuples.sumOf { w(it) })
                for (t in uncertainTuples) {
                    val next = HashSet<Long>(sums)
                    for (s in sums) next += s + w(t)
                    sums = next
                    if (sums.size > MAX_AGGREGATE_VALUES) {
                        raise.raise(KaspError.GroundingError("too many possible values for #sum assignment"))
                    }
                }
                sums.sorted().map(Term::Num)
            }
            AggFunction.MIN -> {
                val certainMin = certainTuples.minOfOrNull { w(it) }
                val values = uncertainTuples.map { w(it) }.filter { certainMin == null || it < certainMin }.toSortedSet()
                values.map<Long, Term>(Term::Num) + listOf(certainMin?.let(Term::Num) ?: Term.Sup)
            }
            AggFunction.MAX -> {
                val certainMax = certainTuples.maxOfOrNull { w(it) }
                val values = uncertainTuples.map { w(it) }.filter { certainMax == null || it > certainMax }.toSortedSet()
                values.map<Long, Term>(Term::Num) + listOf(certainMax?.let(Term::Num) ?: Term.Inf)
            }
        }
    }

    // ==========================================================================================
    // Finalisation
    // ==========================================================================================

    private fun finish(shows: List<ShowDirective>): GroundProgram {
        // Atoms that never became possible are false: drop them from negative literals and
        // compact the atom table to the possible atoms only.
        val newId = IntArray(atomList.size) { -1 }
        val atoms = ArrayList<Atom>()
        for (id in atomList.indices) if (possible[id]) {
            newId[id] = atoms.size
            atoms += atomList[id]
        }
        fun ids(xs: List<Int>) = xs.map { newId[it] }
        fun negs(xs: List<Int>) = xs.filter { possible[it] }.map { newId[it] }
        fun body(bd: GBody) = GBody(
            ids(bd.pos),
            negs(bd.neg),
            bd.aggs.map { a ->
                GAggLit(
                    a.aggregate.copy(elements = a.aggregate.elements.map { e -> GAggElement(e.tuple, ids(e.pos), negs(e.neg)) }),
                    a.negated,
                )
            },
        )
        // Facts derived after a rule was recorded make some rules redundant or simplify them.
        val rules = groundRules.mapNotNull { r ->
            if (r.kind != HeadKind.CONSTRAINT && r.head.any { certain[it] }) return@mapNotNull null
            simplified(r.body)?.let { GRule(r.kind, ids(r.head), body(it)) }
        }.distinct()
        val weak = groundWeak.mapNotNull { w -> simplified(w.body)?.let { w.copy(body = body(it)) } }.distinct()
        val certainOut = BooleanArray(atoms.size) { certain[atomIds.getValue(atoms[it])] }

        val showAll = shows.isEmpty()
        val shownSignatures = shows.mapNotNull { it.signature }.toSet()
        val shown = BooleanArray(atoms.size) { i ->
            val a = atoms[i]
            !a.predicate.startsWith(AUX_PREFIX) && (showAll || a.signature in shownSignatures)
        }
        return GroundProgram(atoms, certainOut, shown, rules, weak, inconsistent)
    }

    /** Removes true facts from a body; `null` if a fact occurs negatively (the body is false). */
    private fun simplified(b: GBody): GBody? {
        if (b.neg.any { certain[it] }) return null
        if (b.pos.none { certain[it] }) return b
        return b.copy(pos = b.pos.filterNot { certain[it] })
    }

    // ==========================================================================================
    // Relation storage with lazily built hash indexes
    // ==========================================================================================

    private class Relation {
        val atoms = ArrayList<Atom>()
        private val indexes = HashMap<Long, HashMap<List<Term>, IntList>>()

        val size: Int get() = atoms.size

        fun add(atom: Atom) {
            val position = atoms.size
            atoms += atom
            for ((mask, index) in indexes) index.getOrPut(key(atom, mask)) { IntList() }.add(position)
        }

        fun lookup(mask: Long, key: List<Term>): IntList? {
            val index = indexes.getOrPut(mask) {
                val idx = HashMap<List<Term>, IntList>()
                atoms.forEachIndexed { p, a -> idx.getOrPut(key(a, mask)) { IntList() }.add(p) }
                idx
            }
            return index[key]
        }

        private fun key(atom: Atom, mask: Long): List<Term> {
            val out = ArrayList<Term>()
            for (i in atom.args.indices) if (mask and (1L shl i) != 0L) out += atom.args[i]
            return out
        }
    }
}
