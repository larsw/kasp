package io.kasp.solve

import io.kasp.Optimization
import io.kasp.OptimizationStrategy
import io.kasp.ground.GAggregate
import io.kasp.ground.GBody
import io.kasp.ground.GroundProgram
import io.kasp.ground.HeadKind
import io.kasp.syntax.AggFunction
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kasp.util.IntList

/** A model: the true atom ids, and the cost per level (highest level first). */
internal class Model(val trueAtoms: IntArray, val cost: List<Pair<Long, Long>>, val rawCost: LongArray)

/**
 * Plain counters of one solving run. Unsynchronised `Long` fields: an engine is driven by one
 * thread at a time, and the fields are only bumped, never allocated. In a parallel run every
 * engine has counters of its own ([worker]), and [total] adds them up; a thread reading the
 * counters of a running engine may see values that are a little out of date, and sees the final
 * ones once the engine's thread has ended.
 */
internal class SolverCounters {
    private val workers = java.util.concurrent.CopyOnWriteArrayList<SolverCounters>()

    /** Threads of the run. */
    @JvmField var threads = 1

    /** The engine of a portfolio that finished first, if a portfolio ran. */
    @Volatile
    @JvmField var winner: String? = null

    /** New counters for an engine on a thread of its own. */
    fun worker(): SolverCounters = SolverCounters().also { workers += it }

    /** The sum of a counter over this object and its workers. */
    inline fun total(counter: (SolverCounters) -> Long): Long {
        var sum = counter(this)
        for (w in workers) sum += counter(w)
        return sum
    }

    @JvmField var groundNanos = 0L
    @JvmField var solveNanos = 0L
    @JvmField var groundAtoms = 0L
    @JvmField var groundRules = 0L
    @JvmField var satVariables = 0L
    @JvmField var satClauses = 0L
    @JvmField var conflicts = 0L
    @JvmField var decisions = 0L
    @JvmField var restarts = 0L
    @JvmField var learntClauses = 0L
    @JvmField var unfoundedChecks = 0L
    @JvmField var loopNogoods = 0L
}

/**
 * Lazily enumerates answer sets of a ground program. With more than one thread the work is done
 * by [parallelAnswerSets], except for [Optimization.IMPROVING] with weak constraints, whose answer
 * sets come in an order that one search produces.
 */
internal fun answerSets(
    gp: GroundProgram,
    models: Int,
    optimization: Optimization,
    strategy: OptimizationStrategy,
    tuning: SatTuning,
    counters: SolverCounters = SolverCounters(),
    threads: Int = 1,
): ModelSequence {
    val improving = gp.weak.isNotEmpty() && optimization == Optimization.IMPROVING
    if (threads > 1 && !improving) return parallelAnswerSets(gp, models, optimization, strategy, tuning, counters, threads)
    return ModelSequence.of(sequentialAnswerSets(gp, models, optimization, strategy, tuning, counters))
}

private fun sequentialAnswerSets(
    gp: GroundProgram,
    models: Int,
    optimization: Optimization,
    strategy: OptimizationStrategy,
    tuning: SatTuning,
    counters: SolverCounters,
): Sequence<Model> = sequence {
    if (gp.weak.isEmpty() || optimization == Optimization.IGNORE) {
        enumerate(timedEngine(gp, null, strict = false, useCosts = gp.weak.isNotEmpty(), tuning, counters), models)
        return@sequence
    }
    // Core-guided optimisation finds no improving answer sets, so IMPROVING always uses branch and bound.
    if (optimization == Optimization.OPTIMAL && strategy == OptimizationStrategy.CORE_GUIDED) {
        coreGuided(gp, models, tuning, counters)
        return@sequence
    }
    val improving = timedEngine(gp, null, strict = true, useCosts = true, tuning, counters)
    var best: Model? = null
    var count = 0
    while (timed(counters) { improving.sat.solve() }) {
        val m = improving.model()
        best = m
        if (optimization == Optimization.IMPROVING) {
            yield(m)
            count++
            if (models in 1..count) return@sequence
        }
        improving.bound = m.rawCost
    }
    if (optimization == Optimization.OPTIMAL && best != null) {
        // The last improving answer set is optimal; a second search is needed only for the others.
        if (models == 1) {
            yield(best)
        } else {
            enumerate(timedEngine(gp, best.rawCost, strict = false, useCosts = true, tuning, counters), models)
        }
    }
}

/**
 * Optimal answer sets by core-guided optimisation ([CoreGuided]): the optimisation ends with an
 * optimal answer set, and the others are the further models under the same assumptions.
 */
private suspend fun SequenceScope<Model>.coreGuided(gp: GroundProgram, models: Int, tuning: SatTuning, counters: SolverCounters) {
    val engine = timedEngine(gp, null, strict = false, useCosts = true, tuning, counters)
    val optimizer = CoreGuided(engine)
    val found = timed(counters) { optimizer.optimize() }
    counters.satVariables = engine.sat.variableCount.toLong()
    counters.satClauses = engine.sat.clauseCount.toLong()
    if (!found) return
    var count = 0
    while (true) {
        yield(engine.model())
        count++
        if (models in 1..count) return
        if (!timed(counters) { engine.sat.blockDecisions() && engine.sat.solve(optimizer.assumptions) }) return
    }
}

private suspend fun SequenceScope<Model>.enumerate(engine: Engine, models: Int) {
    var count = 0
    val counters = engine.sat.counters
    while (timed(counters) { engine.sat.solve() }) {
        yield(engine.model())
        count++
        if (models in 1..count) return
        if (!timed(counters) { engine.sat.blockDecisions() }) return
    }
}

private inline fun <T> timed(counters: SolverCounters, block: () -> T): T {
    val start = System.nanoTime()
    try {
        return block()
    } finally {
        counters.solveNanos += System.nanoTime() - start
    }
}

private fun timedEngine(
    gp: GroundProgram,
    bound: LongArray?,
    strict: Boolean,
    useCosts: Boolean,
    tuning: SatTuning,
    counters: SolverCounters,
): Engine = timed(counters) {
    Engine(gp, bound, strict, useCosts, tuning, counters).also {
        counters.satVariables = it.sat.variableCount.toLong()
        counters.satClauses = it.sat.clauseCount.toLong()
    }
}

/**
 * Translation of a ground program into the SAT core plus the ASP-specific [Theory]:
 *  - Clark completion with shifted supports for disjunctive heads;
 *  - aggregates as (weight) constraints over tuple literals;
 *  - unfounded set propagation for head-cycle-free strongly connected components;
 *  - a minimality check (nested SAT call) for components that are not head-cycle-free;
 *  - lexicographic branch-and-bound for weak constraints (with [bound]), or their cost literals
 *    for [CoreGuided] optimisation.
 */
internal class Engine(
    private val gp: GroundProgram,
    var bound: LongArray?,
    private val strict: Boolean,
    useCosts: Boolean,
    private val tuning: SatTuning,
    counters: SolverCounters = SolverCounters(),
    private val cancellation: Cancellation? = null,
    /** In a portfolio: the best answer set of all engines, whose cost is the bound instead of [bound]. */
    private val shared: SharedBound? = null,
) : Theory {
    val sat = SatSolver(tuning, counters).also { it.cancellation = cancellation }
    private val n = gp.size
    private val atomVar = IntArray(n)
    private val trueLit: Int
    private val falseLit: Int

    private val andCache = HashMap<List<Int>, Int>()
    private val aggCache = HashMap<GAggregate, Int>()
    private val geqCache = HashMap<Pair<List<Pair<Int, Long>>, Long>, Int>()

    private val ruleBody = IntArray(gp.rules.size)
    private val ruleSupports = arrayOfNulls<IntArray>(gp.rules.size)

    // Weak constraints
    private val costLits = IntList()
    private val costWeights = ArrayList<Long>()
    private val costLevel = IntList()
    private val levels: LongArray
    private val offsets: LongArray

    // Unfounded set checking
    private val componentOf = IntArray(n) { -1 }
    private val localIndex = IntArray(n)
    private val hcf = ArrayList<HcfComponent>()
    private val nonHcf = ArrayList<NonHcfComponent>()

    init {
        for (i in 0 until n) atomVar[i] = sat.newVar(preferFalse = true)
        val t = sat.newVar(preferFalse = false)
        trueLit = posLit(t)
        falseLit = negLit(t)
        sat.addClause(intArrayOf(trueLit))
        if (gp.inconsistent) sat.addClause(intArrayOf())

        for (i in 0 until n) if (gp.certain[i]) sat.addClause(intArrayOf(posLit(atomVar[i])))
        translateRules()
        val weakLevels = if (useCosts) translateWeak() else emptyList()
        levels = weakLevels.toLongArray()
        offsets = LongArray(levels.size)
        if (useCosts) computeOffsets()
        buildComponents()
        sat.theory = this
    }

    // ==========================================================================================
    // Boolean helpers
    // ==========================================================================================

    private fun atomLit(id: Int): Int = posLit(atomVar[id])

    /** The literal of the atom with the given id in the ground program. */
    fun atomLiteral(id: Int): Int = atomLit(id)

    /** Literal equivalent to the conjunction of [input]. */
    private fun andLit(input: List<Int>): Int {
        if (falseLit in input) return falseLit
        val lits = input.filter { it != trueLit }.distinct().sorted()
        if (lits.isEmpty()) return trueLit
        if (lits.size == 1) return lits[0]
        for (i in 1 until lits.size) if (lits[i] == negate(lits[i - 1])) return falseLit
        return andCache.getOrPut(lits) {
            val b = posLit(sat.newVar(preferFalse = true))
            for (l in lits) sat.addClause(intArrayOf(negate(b), l))
            sat.addClause((lits.map(::negate) + b).toIntArray())
            b
        }
    }

    private fun orLit(input: List<Int>): Int = negate(andLit(input.map(::negate)))

    private fun bodyLit(body: GBody): Int {
        val lits = ArrayList<Int>(body.pos.size + body.neg.size + body.aggs.size)
        body.pos.forEach { lits += atomLit(it) }
        body.neg.forEach { lits += negate(atomLit(it)) }
        body.aggs.forEach { a -> aggregateLit(a.aggregate).let { lits += if (a.negated) negate(it) else it } }
        return andLit(lits)
    }

    // ==========================================================================================
    // Rules and completion
    // ==========================================================================================

    private fun translateRules() {
        val supports = Array(n) { IntList(2) }
        gp.rules.forEachIndexed { r, rule ->
            val beta = bodyLit(rule.body)
            ruleBody[r] = beta
            when (rule.kind) {
                HeadKind.CONSTRAINT -> sat.addClause(intArrayOf(negate(beta)))
                HeadKind.CHOICE -> {
                    val h = rule.head.single()
                    supports[h].add(beta)
                    ruleSupports[r] = intArrayOf(beta)
                }
                HeadKind.DISJUNCTIVE -> {
                    sat.addClause((rule.head.map(::atomLit) + negate(beta)).toIntArray())
                    val sup = IntArray(rule.head.size) { i ->
                        if (rule.head.size == 1) {
                            beta
                        } else {
                            andLit(listOf(beta) + rule.head.filterIndexed { j, _ -> j != i }.map { negate(atomLit(it)) })
                        }
                    }
                    ruleSupports[r] = sup
                    rule.head.forEachIndexed { i, h -> supports[h].add(sup[i]) }
                }
            }
        }
        for (a in 0 until n) {
            if (gp.certain[a]) continue
            val s = supports[a].toIntArray()
            if (trueLit in s) continue
            sat.addClause(s.filter { it != falseLit }.toIntArray() + negate(atomLit(a)))
        }
    }

    // ==========================================================================================
    // Aggregates
    // ==========================================================================================

    private fun aggregateLit(agg: GAggregate): Int = aggCache.getOrPut(agg) {
        // One literal per distinct tuple: true iff some element with that tuple has a true condition.
        val byTuple = LinkedHashMap<List<Term>, MutableList<Int>>()
        for (e in agg.elements) {
            val cond = andLit(e.pos.map(::atomLit) + e.neg.map { negate(atomLit(it)) })
            byTuple.getOrPut(e.tuple) { ArrayList() } += cond
        }
        val tuples = byTuple.map { (t, conds) -> t to orLit(conds) }
        andLit(agg.guards.map { g -> guardLit(agg.function, tuples, g.op, g.value) })
    }

    private fun weightOf(fn: AggFunction, tuple: List<Term>): Long =
        if (fn == AggFunction.COUNT) 1L else (tuple.first() as Term.Num).value

    /** Literal for `AGG op value`. */
    private fun guardLit(fn: AggFunction, tuples: List<Pair<List<Term>, Int>>, op: CmpOp, value: Term): Int {
        val atLeast: (Long) -> Int = when (fn) {
            AggFunction.COUNT, AggFunction.SUM -> { k -> geq(tuples.map { it.second to weightOf(fn, it.first) }, k) }
            AggFunction.MIN -> { k -> andLit(tuples.filter { weightOf(fn, it.first) < k }.map { negate(it.second) }) }
            AggFunction.MAX -> { k -> orLit(tuples.filter { weightOf(fn, it.first) >= k }.map { it.second }) }
        }
        if (value is Term.Num) {
            val k = value.value
            return when (op) {
                CmpOp.GE -> atLeast(k)
                CmpOp.GT -> atLeast(k + 1)
                CmpOp.LE -> negate(atLeast(k + 1))
                CmpOp.LT -> negate(atLeast(k))
                CmpOp.EQ -> andLit(listOf(atLeast(k), negate(atLeast(k + 1))))
                CmpOp.NE -> orLit(listOf(negate(atLeast(k)), atLeast(k + 1)))
            }
        }
        // #inf / #sup guards (only reachable for #min / #max): the empty set has value #sup (#min)
        // or #inf (#max); every non-empty set has an integer value.
        val empty = andLit(tuples.map { negate(it.second) })
        val isSup = value == Term.Sup
        val emptyValueIsSup = fn == AggFunction.MIN
        return when {
            // Comparing with the value the empty set takes.
            isSup == emptyValueIsSup -> when (op) {
                CmpOp.EQ -> empty
                CmpOp.NE -> negate(empty)
                CmpOp.GE -> if (isSup) empty else trueLit
                CmpOp.LE -> if (isSup) trueLit else empty
                CmpOp.GT -> if (isSup) falseLit else negate(empty)
                CmpOp.LT -> if (isSup) negate(empty) else falseLit
            }
            // Comparing with the opposite extreme, which no value equals.
            else -> when (op) {
                CmpOp.EQ -> falseLit
                CmpOp.NE -> trueLit
                CmpOp.GE, CmpOp.GT -> if (isSup) falseLit else trueLit
                CmpOp.LE, CmpOp.LT -> if (isSup) trueLit else falseLit
            }
        }
    }

    /** Literal for `sum of weights of true literals >= k`. */
    private fun geq(pairs: List<Pair<Int, Long>>, k: Long): Int {
        var bound = k
        val merged = LinkedHashMap<Int, Long>()
        for ((lit, w) in pairs) {
            when {
                w == 0L || lit == falseLit -> Unit
                lit == trueLit -> bound -= w
                w < 0 -> {
                    merged.merge(negate(lit), -w, Long::plus); bound -= w
                }
                else -> merged.merge(lit, w, Long::plus)
            }
        }
        // x and not-x together: w1*x + w2*(1-x) = min + ...
        for (lit in merged.keys.toList()) {
            val a = merged[lit] ?: continue
            val b = merged[negate(lit)] ?: continue
            val m = minOf(a, b)
            bound -= m
            if (a == m) merged.remove(lit) else merged[lit] = a - m
            if (b == m) merged.remove(negate(lit)) else merged[negate(lit)] = b - m
        }
        val total = merged.values.sum()
        if (bound <= 0) return trueLit
        if (bound > total) return falseLit
        val lits = merged.keys.toList()
        if (merged.values.all { it >= bound }) return orLit(lits)
        if (bound == total) return andLit(lits)
        val key = merged.entries.map { it.key to it.value }.sortedBy { it.first } to bound
        return geqCache.getOrPut(key) {
            val h = posLit(sat.newVar(preferFalse = true))
            val wc = WeightConstraint(h, lits.toIntArray(), merged.values.toLongArray(), bound)
            sat.addPropagator(wc, wc.variables)
            h
        }
    }

    // ==========================================================================================
    // Weak constraints
    // ==========================================================================================

    private fun translateWeak(): List<Long> {
        val groups = LinkedHashMap<Triple<Long, Long, List<Term>>, MutableList<Int>>()
        for (w in gp.weak) groups.getOrPut(Triple(w.weight, w.level, w.key)) { ArrayList() } += bodyLit(w.body)
        val lvls = groups.keys.map { it.second }.distinct().sortedDescending()
        for ((key, bodies) in groups) {
            val weight = key.first
            if (weight == 0L) continue
            val violated = orLit(bodies)
            val li = lvls.indexOf(key.second)
            if (weight > 0) {
                costLits.add(violated); costWeights += weight
            } else {
                costLits.add(negate(violated)); costWeights += -weight
            }
            costLevel.add(li)
        }
        return lvls
    }

    private fun computeOffsets() {
        val groups = LinkedHashSet<Triple<Long, Long, List<Term>>>()
        for (w in gp.weak) groups += Triple(w.weight, w.level, w.key)
        for (g in groups) if (g.first < 0) offsets[levels.indexOf(g.second)] += g.first
    }

    /** Number of priority levels of the weak constraints; level index 0 is the highest priority. */
    val levelCount: Int get() = levels.size

    /**
     * The literals that cost their (positive) weight at level index [level] when true. Literals
     * that occur more than once (different tuples with the same violation) are listed each time.
     */
    fun costLiterals(level: Int): List<Pair<Int, Long>> =
        (0 until costLits.size).filter { costLevel[it] == level }.map { costLits[it] to costWeights[it] }

    /** Cost per level index of the current assignment, without the offsets of negative weights. */
    fun rawCost(): LongArray = currentCost()

    /** A literal equivalent to "at least [k] of [lits] are true". Only at decision level 0. */
    fun atLeast(lits: IntArray, k: Int): Int = geq(lits.map { it to 1L }, k.toLong())

    private fun currentCost(): LongArray {
        val c = LongArray(levels.size)
        for (i in 0 until costLits.size) if (sat.isTrue(costLits[i])) c[costLevel[i]] += costWeights[i]
        return c
    }

    private fun boundViolation(): IntArray? {
        val b = (if (shared != null) shared.model?.rawCost else bound) ?: return null
        val lb = currentCost()
        var deciding = -1
        var cmp = 0
        for (i in lb.indices) if (lb[i] != b[i]) {
            cmp = lb[i].compareTo(b[i]); deciding = i; break
        }
        val violated = if (cmp == 0) strict else cmp > 0
        if (!violated) return null
        val upto = if (deciding == -1) levels.size - 1 else deciding
        val out = IntList()
        for (i in 0 until costLits.size) {
            if (costLevel[i] <= upto && sat.isTrue(costLits[i])) out.add(negate(costLits[i]))
        }
        return out.toIntArray()
    }

    // ==========================================================================================
    // Models
    // ==========================================================================================

    fun model(): Model {
        val atoms = IntList()
        for (i in 0 until n) if (sat.modelValue(atomVar[i])) atoms.add(i)
        val raw = currentCost()
        val cost = levels.indices.map { levels[it] to raw[it] + offsets[it] }
        return Model(atoms.toIntArray(), cost, raw)
    }

    // ==========================================================================================
    // Components of the positive dependency graph
    // ==========================================================================================

    private class HcfComponent(val atoms: IntArray) {
        val entryLit = IntList()
        val entryHead = IntList()
        val entryInternal = ArrayList<IntArray>()
        lateinit var headEntries: Array<IntList>
        lateinit var internalOccurrences: Array<IntList>
        var dirty = true
    }

    private class NonHcfComponent(val id: Int, val atoms: IntArray, val rules: IntArray)

    private fun buildComponents() {
        val successors = arrayOfNulls<IntList>(n)
        val selfLoop = BooleanArray(n)
        gp.rules.forEach { rule ->
            if (rule.kind == HeadKind.CONSTRAINT) return@forEach
            // Facts are founded unconditionally: they never take part in loops.
            for (h in rule.head) for (b in rule.body.pos) {
                if (gp.certain[h] || gp.certain[b]) continue
                (successors[h] ?: IntList(2).also { successors[h] = it }).add(b)
                if (h == b) selfLoop[h] = true
            }
        }
        val components = stronglyConnectedComponents(n) { successors[it] }
        var nextId = 0
        val nonTrivial = ArrayList<IntArray>()
        for (c in components) {
            if (c.size == 1 && !selfLoop[c[0]]) continue
            val id = nextId++
            c.forEachIndexed { i, a -> componentOf[a] = id; localIndex[a] = i }
            nonTrivial += c
        }
        if (nonTrivial.isEmpty()) return

        val rulesOf = Array(nonTrivial.size) { IntList() }
        val headCycle = BooleanArray(nonTrivial.size)
        gp.rules.forEachIndexed { r, rule ->
            if (rule.kind == HeadKind.CONSTRAINT) return@forEachIndexed
            val comps = rule.head.map { componentOf[it] }.filter { it >= 0 }
            comps.distinct().forEach { rulesOf[it].add(r) }
            if (comps.size != comps.distinct().size) comps.groupingBy { it }.eachCount().forEach { (c, k) -> if (k > 1) headCycle[c] = true }
        }

        for ((id, atoms) in nonTrivial.withIndex()) {
            val rules = rulesOf[id].toIntArray()
            if (headCycle[id]) {
                nonHcf += NonHcfComponent(id, atoms, rules)
                continue
            }
            val comp = HcfComponent(atoms)
            for (r in rules) {
                val rule = gp.rules[r]
                rule.head.forEachIndexed { i, h ->
                    if (componentOf[h] != id) return@forEachIndexed
                    comp.entryLit.add(ruleSupports[r]!![i])
                    comp.entryHead.add(localIndex[h])
                    comp.entryInternal += rule.body.pos.filter { componentOf[it] == id }.map { localIndex[it] }.distinct().toIntArray()
                }
            }
            val m = atoms.size
            comp.headEntries = Array(m) { IntList(2) }
            comp.internalOccurrences = Array(m) { IntList(2) }
            for (e in 0 until comp.entryHead.size) {
                comp.headEntries[comp.entryHead[e]].add(e)
                for (a in comp.entryInternal[e]) comp.internalOccurrences[a].add(e)
            }
            val vars = (atoms.map { atomVar[it] } + comp.entryLit.toList().map(::varOf)).toIntArray()
            sat.addPropagator({ comp.dirty = true; null }, vars)
            hcf += comp
        }
    }

    // ==========================================================================================
    // Theory: bound, unfounded sets, minimality
    // ==========================================================================================

    override fun check(solver: SatSolver, total: Boolean): List<IntArray> {
        boundViolation()?.let { return listOf(it) }
        for (c in hcf) {
            if (!total && !c.dirty) continue
            c.dirty = false
            sat.counters.unfoundedChecks++
            val nogoods = unfounded(c)
            if (nogoods.isNotEmpty()) {
                sat.counters.loopNogoods += nogoods.size
                c.dirty = true
                return nogoods
            }
        }
        if (total) for (c in nonHcf) {
            sat.counters.unfoundedChecks++
            minimality(c)?.let {
                sat.counters.loopNogoods++
                return listOf(it)
            }
        }
        return emptyList()
    }

    /** Loop nogoods for the greatest unfounded set of a head-cycle-free component, if non-empty. */
    private fun unfounded(c: HcfComponent): List<IntArray> {
        val m = c.atoms.size
        val candidate = BooleanArray(m) { !sat.isFalse(atomLit(c.atoms[it])) }
        val founded = BooleanArray(m)
        val entries = c.entryHead.size
        val remaining = IntArray(entries) { c.entryInternal[it].size }
        val queue = IntList()
        for (e in 0 until entries) {
            val h = c.entryHead[e]
            if (remaining[e] == 0 && candidate[h] && !founded[h] && !sat.isFalse(c.entryLit[e])) {
                founded[h] = true; queue.add(h)
            }
        }
        while (!queue.isEmpty()) {
            val a = queue.removeLast()
            val occ = c.internalOccurrences[a]
            for (k in 0 until occ.size) {
                val e = occ[k]
                if (--remaining[e] == 0) {
                    val h = c.entryHead[e]
                    if (candidate[h] && !founded[h] && !sat.isFalse(c.entryLit[e])) {
                        founded[h] = true; queue.add(h)
                    }
                }
            }
        }
        val unfounded = (0 until m).filter { candidate[it] && !founded[it] }
        if (unfounded.isEmpty()) return emptyList()
        val inU = BooleanArray(m)
        unfounded.forEach { inU[it] = true }
        val external = LinkedHashSet<Int>()
        for (a in unfounded) {
            val hs = c.headEntries[a]
            for (k in 0 until hs.size) {
                val e = hs[k]
                if (c.entryInternal[e].none { inU[it] }) external += c.entryLit[e]
            }
        }
        val ext = external.toIntArray()
        return unfounded.map { a -> intArrayOf(negate(atomLit(c.atoms[a]))) + ext }
    }

    /**
     * Checks that the true atoms of a non-head-cycle-free component contain no unfounded set,
     * by searching (with a fresh SAT solver) for a smaller model of the reduct. Returns a
     * nogood excluding the current assignment if one exists.
     */
    private fun minimality(c: NonHcfComponent): IntArray? {
        val inM = c.atoms.filter { sat.isTrue(atomLit(it)) }
        if (inM.isEmpty()) return null
        val sub = SatSolver(tuning, sat.counters)
        sub.cancellation = cancellation
        val x = HashMap<Int, Int>()
        for (a in inM) x[a] = sub.newVar()
        fun internalPremises(rulePos: List<Int>) = rulePos.filter { componentOf[it] == c.id }.map { negLit(x.getValue(it)) }

        for (r in c.rules) {
            if (!sat.isTrue(ruleBody[r])) continue
            val rule = gp.rules[r]
            val clause = when (rule.kind) {
                HeadKind.DISJUNCTIVE -> {
                    val trueHeads = rule.head.filter { sat.isTrue(atomLit(it)) }
                    if (trueHeads.any { componentOf[it] != c.id }) continue
                    trueHeads.map { posLit(x.getValue(it)) } + internalPremises(rule.body.pos)
                }
                HeadKind.CHOICE -> {
                    val h = rule.head.single()
                    if (componentOf[h] != c.id || !sat.isTrue(atomLit(h))) continue
                    listOf(posLit(x.getValue(h))) + internalPremises(rule.body.pos)
                }
                HeadKind.CONSTRAINT -> continue
            }
            sub.addClause(clause.toIntArray())
        }
        sub.addClause(inM.map { negLit(x.getValue(it)) }.toIntArray())
        // After a cancellation the verdict means nothing; the outer search gives up as well.
        if (!sub.solve()) return null

        val u = inM.filter { !sub.modelValue(x.getValue(it)) }.toSet()
        val nogood = LinkedHashSet<Int>()
        u.forEach { nogood += negate(atomLit(it)) }
        for (r in c.rules) {
            val rule = gp.rules[r]
            if (rule.head.none { it in u } || rule.body.pos.any { it in u }) continue
            if (!sat.isTrue(ruleBody[r])) {
                nogood += ruleBody[r]
            } else {
                val witness = rule.head.firstOrNull { it !in u && sat.isTrue(atomLit(it)) }
                    ?: error("minimality check produced an inconsistent unfounded set")
                nogood += negate(atomLit(witness))
            }
        }
        return nogood.toIntArray()
    }
}

/** Iterative Tarjan; components are returned in reverse topological order. */
internal fun stronglyConnectedComponents(n: Int, successors: (Int) -> IntList?): List<IntArray> {
    val index = IntArray(n) { -1 }
    val low = IntArray(n)
    val onStack = BooleanArray(n)
    val stack = IntList()
    val result = ArrayList<IntArray>()
    var counter = 0
    val callStack = IntList()
    val edgePos = IntArray(n)

    for (root in 0 until n) {
        if (index[root] != -1) continue
        callStack.add(root)
        index[root] = counter; low[root] = counter; counter++
        stack.add(root); onStack[root] = true
        while (!callStack.isEmpty()) {
            val v = callStack.last()
            val succ = successors(v)
            if (succ != null && edgePos[v] < succ.size) {
                val w = succ[edgePos[v]++]
                if (index[w] == -1) {
                    index[w] = counter; low[w] = counter; counter++
                    stack.add(w); onStack[w] = true
                    callStack.add(w)
                } else if (onStack[w]) {
                    low[v] = minOf(low[v], index[w])
                }
            } else {
                callStack.removeLast()
                if (!callStack.isEmpty()) {
                    val parent = callStack.last()
                    low[parent] = minOf(low[parent], low[v])
                }
                if (low[v] == index[v]) {
                    val comp = IntList()
                    while (true) {
                        val w = stack.removeLast()
                        onStack[w] = false
                        comp.add(w)
                        if (w == v) break
                    }
                    result += comp.toIntArray()
                }
            }
        }
    }
    return result
}
