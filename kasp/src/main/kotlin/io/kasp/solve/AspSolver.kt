package io.kasp.solve

import io.kasp.Optimization
import io.kasp.OptimizationStrategy
import io.kasp.ground.GAggregate
import io.kasp.ground.GBody
import io.kasp.ground.GRule
import io.kasp.ground.GroundProgram
import io.kasp.ground.HeadKind
import io.kasp.syntax.AggFunction
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder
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

    /** Records the size of the ground program [gp], which took [nanos] to make. */
    fun grounded(gp: GroundProgram, nanos: Long) {
        groundNanos = nanos
        groundAtoms = gp.size.toLong()
        groundRules = gp.rules.size.toLong()
    }

    /** Records the size of the SAT problem of [engine]. */
    fun sizes(engine: Engine) {
        satVariables = engine.sat.variableCount.toLong()
        satClauses = engine.sat.clauseCount.toLong()
    }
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
    counters.sizes(engine)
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

/**
 * A ground program for several runs under different assumptions, each a list of atoms assumed true (atom
 * id * 2) or false (atom id * 2 + 1). An answer set found under assumptions is one of the program with the
 * constraints `:- not a.` and `:- b.` for the atoms `a` assumed true and `b` assumed false.
 *
 * On one thread and without weak constraints the runs share an engine, with what it has learnt: assumptions
 * are decisions, never clauses, so whatever the engine derives holds under any others. The clauses that
 * exclude the answer sets already found do not, so an iteration uses the shared engine for its first
 * answer set only. When it is asked for a second one, it takes the engine over, and the next run makes a
 * new one; if another run has used the engine meanwhile, the iteration makes one of its own.
 *
 * The engine also survives when the program grows, if all it has derived holds for the larger one ([grownTo]).
 */
internal class KeptProgram private constructor(
    val gp: GroundProgram,
    private val tuning: SatTuning,
    /** The shared engine, unless there is none yet, or an iteration or a larger program has taken it over. */
    private var engine: Engine?,
) {
    constructor(gp: GroundProgram, tuning: SatTuning) : this(gp, tuning, null)

    /** Whether the next run on one thread goes on with what earlier ones have learnt. */
    val hasEngine: Boolean get() = engine != null

    /** The searches of the shared engine so far; the last one is that of the answer set it holds. */
    private var searches = 0L

    fun answerSets(
        assumed: IntArray,
        models: Int,
        optimization: Optimization,
        strategy: OptimizationStrategy,
        counters: SolverCounters,
        threads: Int,
    ): ModelSequence =
        if (threads == 1 && gp.weak.isEmpty()) {
            ModelSequence.of(sharing(assumed, models, counters))
        } else {
            answerSets(gp.assuming(assumed), models, optimization, strategy, tuning, counters, threads)
        }

    /**
     * [next], a larger program, for several runs. It gets the shared engine if this program is a bottom of it
     * (see [GroundProgram.continuing]); runs of this program that go on then make engines of their own. The
     * engine is extended when it is next used, so additions without a run in between cost one extension.
     */
    fun grownTo(next: GroundProgram): KeptProgram {
        val continued = (if (engine == null) null else next.continuing(gp)) ?: return KeptProgram(next, tuning)
        return KeptProgram(continued, tuning, engine).also { engine = null }
    }

    private fun sharing(assumed: IntArray, models: Int, counters: SolverCounters): Sequence<Model> = sequence {
        val shared = engine ?: plainEngine(counters)
        // Not kept while it is extended and searches: if that fails (out of memory, say), its state is unknown.
        engine = null
        val search = ++searches
        shared.sat.counters = counters
        val found = timed(counters) {
            shared.extendTo(gp)
            shared.sat.solve(shared.literals(assumed))
        }
        engine = shared
        counters.sizes(shared)
        if (!found) return@sequence
        val first = shared.model()
        yield(first)
        if (models == 1) return@sequence
        val own = if (engine === shared && search == searches) shared.also { engine = null } else plainEngine(counters)
        val more = timed(counters) {
            (if (own === shared) own.sat.blockDecisions() else own.exclude(first)) && own.assert(assumed)
        }
        if (more) enumerate(own, maxOf(models - 1, 0))
    }

    private fun plainEngine(counters: SolverCounters) =
        timedEngine(gp, null, strict = false, useCosts = false, tuning, counters).also { it.sat.assumeFirst = true }
}

/** This program with a constraint for each of the [assumed] atoms (see [KeptProgram]). */
private fun GroundProgram.assuming(assumed: IntArray): GroundProgram {
    if (assumed.isEmpty()) return this
    val constraints = assumed.map { a ->
        val atom = listOf(a ushr 1)
        GRule(HeadKind.CONSTRAINT, emptyList(), if (a and 1 == 0) GBody(emptyList(), atom, emptyList()) else GBody(atom, emptyList(), emptyList()))
    }
    return GroundProgram(atoms, certain, shown, rules + constraints, weak, inconsistent)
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
    Engine(gp, bound, strict, useCosts, tuning, counters).also(counters::sizes)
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
    private var gp: GroundProgram,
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
    private val n: Int get() = gp.size
    private var atomVar = IntArray(n)
    private val trueLit: Int
    private val falseLit: Int

    private val andCache = HashMap<List<Int>, Int>()
    private val aggCache = HashMap<GAggregate, Int>()
    private val geqCache = HashMap<Pair<List<Pair<Int, Long>>, Long>, Int>()

    private var ruleBody = IntArray(gp.rules.size)
    private var ruleSupports = arrayOfNulls<IntArray>(gp.rules.size)

    // Weak constraints
    private val costLits = IntList()
    private val costWeights = ArrayList<Long>()
    private val costLevel = IntList()
    private val levels: LongArray
    private val offsets: LongArray

    // Unfounded set checking
    private var componentOf = IntArray(n) { -1 }
    private var localIndex = IntArray(n)
    private val hcf = ArrayList<LoopComponent>()
    private val nonHcf = ArrayList<NonHcfComponent>()

    init {
        val t = sat.newVar(preferFalse = false)
        trueLit = posLit(t)
        falseLit = negLit(t)
        sat.addClause(intArrayOf(trueLit))
        translateRules(0, 0)
        val weakLevels = if (useCosts) translateWeak() else emptyList()
        levels = weakLevels.toLongArray()
        offsets = LongArray(levels.size)
        if (useCosts) computeOffsets()
        buildComponents(0)
        sat.theory = this
    }

    /**
     * Goes on with [program], of which the program so far is a bottom (see [GroundProgram.continuing]): all
     * clauses, learnt ones included, and loop nogoods stay, and those of the new atoms and rules are added.
     * Not for an engine with a cost bound or clauses that exclude answer sets.
     */
    fun extendTo(program: GroundProgram) {
        if (program === gp) return
        val atoms = n
        val rules = gp.rules.size
        sat.backtrackToRoot()
        gp = program
        atomVar = atomVar.copyOf(n)
        localIndex = localIndex.copyOf(n)
        componentOf = componentOf.copyOf(n).also { it.fill(-1, atoms) }
        ruleBody = ruleBody.copyOf(gp.rules.size)
        ruleSupports = ruleSupports.copyOf(gp.rules.size)
        translateRules(atoms, rules)
        buildComponents(rules)
    }

    // ==========================================================================================
    // Boolean helpers
    // ==========================================================================================

    private fun atomLit(id: Int): Int = posLit(atomVar[id])

    /** The literals of [atoms], each an atom id * 2 for the atom itself, or that + 1 for its negation. */
    fun literals(atoms: IntArray): IntArray = IntArray(atoms.size) { k -> atomLit(atoms[k] ushr 1) xor (atoms[k] and 1) }

    /**
     * Whether [lit] has a value for good: it was assigned at decision level 0, so the value holds
     * in every model the solver can still find.
     */
    private fun fixedTrue(lit: Int): Boolean = sat.decisionLevel == 0 && sat.isTrue(lit)

    /**
     * Literal equivalent to the conjunction of [input]. Literals that are true for good
     * ([fixedTrue]) are left out, and one that is false for good makes the conjunction false, so
     * that a body like `reached(X), in(X,Y)` with `reached(X)` known to be true becomes the
     * literal of `in(X,Y)` itself instead of a new variable equivalent to it.
     */
    private fun andLit(input: List<Int>): Int {
        if (input.any { fixedTrue(negate(it)) }) return falseLit
        val lits = input.filter { !fixedTrue(it) }.distinct().sorted()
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

    /** Translates the atoms from [firstAtom] and the rules from [firstRule] on; no such rule has an earlier atom in its head. */
    private fun translateRules(firstAtom: Int, firstRule: Int) {
        if (gp.inconsistent) sat.addClause(intArrayOf())
        // Certain atoms (facts) are the constant true: they get no variable of their own, so the
        // search does not depend on how many facts there are. Removing facts that no rule uses
        // (as the push-down does) then gives the same SAT problem and the same answer-set order.
        for (i in firstAtom until n) atomVar[i] = if (gp.certain[i]) varOf(trueLit) else sat.newVar(preferFalse = true)
        val supports = Array(n - firstAtom) { IntList(2) }
        // Constraints first: the atoms they force (such as `:- not reached(X).`) are then known when
        // the other bodies are translated, which keeps those bodies short ([andLit]).
        val order = (firstRule until gp.rules.size).sortedBy { if (gp.rules[it].kind == HeadKind.CONSTRAINT) 0 else 1 }
        for (r in order) {
            val rule = gp.rules[r]
            val beta = bodyLit(rule.body)
            ruleBody[r] = beta
            when (rule.kind) {
                HeadKind.CONSTRAINT -> sat.addClause(intArrayOf(negate(beta)))
                HeadKind.CHOICE -> {
                    val h = rule.head.single()
                    supports[h - firstAtom].add(beta)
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
                    rule.head.forEachIndexed { i, h -> supports[h - firstAtom].add(sup[i]) }
                }
            }
        }
        for (a in firstAtom until n) {
            if (gp.certain[a]) continue
            val s = supports[a - firstAtom].toIntArray()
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

    /** Literal for `AGG op value`. A [value] for `#count` or `#sum` is an integer (the grounder decides other guards). */
    private fun guardLit(fn: AggFunction, tuples: List<Pair<List<Term>, Int>>, op: CmpOp, value: Term): Int {
        // The literals of the tuples whose weight w satisfies `w o value`.
        fun weighing(o: CmpOp) = tuples.filter { o.holds(TermOrder.compare(it.first.first(), value)) }.map { it.second }
        val (atLeast, above) = when (fn) {
            AggFunction.COUNT, AggFunction.SUM -> {
                val weights = tuples.map { (t, lit) -> lit to if (fn == AggFunction.COUNT) 1L else (t.first() as Term.Num).value }
                val k = (value as Term.Num).value
                Pair({ geq(weights, k) }, { geq(weights, k + 1) })
            }
            // Without true tuples, a #min is #sup, so at least any value, and a #max is #inf, so above none.
            AggFunction.MIN -> Pair(
                { andLit(weighing(CmpOp.LT).map(::negate)) },
                { if (value == Term.Sup) falseLit else andLit(weighing(CmpOp.LE).map(::negate)) },
            )
            AggFunction.MAX -> Pair(
                { if (value == Term.Inf) trueLit else orLit(weighing(CmpOp.GE)) },
                { orLit(weighing(CmpOp.GT)) },
            )
        }
        return when (op) {
            CmpOp.GE -> atLeast()
            CmpOp.GT -> above()
            CmpOp.LE -> negate(above())
            CmpOp.LT -> negate(atLeast())
            CmpOp.EQ -> andLit(listOf(atLeast(), negate(above())))
            CmpOp.NE -> orLit(listOf(negate(atLeast()), above()))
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

    /** Adds a clause that excludes [model], an answer set, and no other one. Only at decision level 0; false if none is left. */
    fun exclude(model: Model): Boolean {
        val isTrue = BooleanArray(n).also { for (a in model.trueAtoms) it[a] = true }
        return sat.addClause((0 until n).filter { !gp.certain[it] }.map { if (isTrue[it]) negate(atomLit(it)) else atomLit(it) }.toIntArray())
    }

    /** Makes the [assumed] atoms true or false for good (see [literals]). False if no answer set is left. */
    fun assert(assumed: IntArray): Boolean {
        if (assumed.isEmpty()) return true
        sat.backtrackToRoot()
        return literals(assumed).all { sat.addClause(intArrayOf(it)) }
    }

    // ==========================================================================================
    // Components of the positive dependency graph
    // ==========================================================================================

    private class NonHcfComponent(val id: Int, val atoms: IntArray, val rules: IntArray)

    /** Finds the loops through the rules from [firstRule] on: none of them goes through an earlier rule. */
    private fun buildComponents(firstRule: Int) {
        val successors = arrayOfNulls<IntList>(n)
        val selfLoop = BooleanArray(n)
        for (r in firstRule until gp.rules.size) {
            val rule = gp.rules[r]
            if (rule.kind == HeadKind.CONSTRAINT) continue
            // Facts are founded unconditionally: they never take part in loops.
            for (h in rule.head) for (b in rule.body.pos) {
                if (gp.certain[h] || gp.certain[b]) continue
                (successors[h] ?: IntList(2).also { successors[h] = it }).add(b)
                if (h == b) selfLoop[h] = true
            }
        }
        val components = stronglyConnectedComponents(n) { successors[it] }
        val firstId = hcf.size + nonHcf.size
        var nextId = firstId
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
        for (r in firstRule until gp.rules.size) {
            val rule = gp.rules[r]
            if (rule.kind == HeadKind.CONSTRAINT) continue
            val comps = rule.head.map { componentOf[it] - firstId }.filter { it >= 0 }
            comps.distinct().forEach { rulesOf[it].add(r) }
            if (comps.size != comps.distinct().size) comps.groupingBy { it }.eachCount().forEach { (c, k) -> if (k > 1) headCycle[c] = true }
        }

        for ((k, atoms) in nonTrivial.withIndex()) {
            val id = firstId + k
            val rules = rulesOf[k].toIntArray()
            if (headCycle[k]) {
                nonHcf += NonHcfComponent(id, atoms, rules)
                continue
            }
            val entryLit = IntList()
            val entryHead = IntList()
            val entryInternal = ArrayList<IntArray>()
            for (r in rules) {
                val rule = gp.rules[r]
                rule.head.forEachIndexed { i, h ->
                    if (componentOf[h] != id) return@forEachIndexed
                    entryLit.add(ruleSupports[r]!![i])
                    entryHead.add(localIndex[h])
                    entryInternal += rule.body.pos.filter { componentOf[it] == id }.map { localIndex[it] }.distinct().toIntArray()
                }
            }
            val comp = LoopComponent(
                atomLits = IntArray(atoms.size) { atomLit(atoms[it]) },
                entryLit = entryLit.toIntArray(),
                entryHead = entryHead.toIntArray(),
                entryInternal = entryInternal.toTypedArray(),
            )
            for ((v, p) in comp.propagators()) sat.addPropagator(p, intArrayOf(v))
            hcf += comp
        }
    }

    // ==========================================================================================
    // Theory: bound, unfounded sets, minimality
    // ==========================================================================================

    override fun check(solver: SatSolver, total: Boolean): List<IntArray> {
        boundViolation()?.let { return listOf(it) }
        for (c in hcf) {
            when (val result = c.check(sat)) {
                LoopComponent.Result.Founded -> continue
                LoopComponent.Result.Implied -> {
                    sat.counters.loopNogoods++
                    return emptyList()
                }
                is LoopComponent.Result.Conflict -> {
                    sat.counters.loopNogoods++
                    return listOf(result.nogood)
                }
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
