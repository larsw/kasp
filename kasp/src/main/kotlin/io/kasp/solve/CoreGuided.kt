package io.kasp.solve

/**
 * Core-guided optimisation of the weak constraints with OLL (Andres, Kaufmann, Matheis and
 * Schaub, ICLP 2012; Morgado, Dodaro and Marques-Silva, CP 2014), one priority level after the
 * other from the highest.
 *
 * Within a level, every literal that costs its weight when true is assumed false. When the
 * assumptions fail, the failed ones form a core: at least one of its literals is true in every
 * answer set. With `m` the smallest weight in the core, the lower bound grows by `m`, every weight
 * in the core drops by `m`, and "at least 2 of the core are true" becomes a new cost literal of
 * weight `m`, a native weight constraint over the core; "at least j+1" is added once
 * "at least j" is part of a core. Because
 *
 *     m * (number of true core literals) = m + m * (sum over j >= 2 of [at least j are true])
 *
 * holds in every answer set, the cost of an answer set at the level is always the lower bound plus
 * the remaining weights of its true cost literals. So an answer set in which all of them are false
 * is optimal, and the optimal answer sets are exactly those.
 *
 * The cost literals are stratified by weight: only those of weight >= a threshold are assumed,
 * so that the heavy ones yield the first cores. When the assumptions hold, the answer set found is
 * an upper bound; it is optimal if its cost equals the lower bound, and otherwise the threshold
 * drops to the next weight. Cost literals heavier than the gap between the bounds are false in
 * every optimal answer set and become unit clauses.
 *
 * Once a level is optimal, its remaining cost literals become unit clauses (false), and the next
 * level is optimised. The assumptions are never added as clauses while a level is optimised, so
 * learnt clauses stay valid when they change.
 *
 * In a portfolio, [shared] holds the best answer set any engine has found. Every answer set found
 * here is offered to it, and its cost is an upper bound here as soon as it is optimal at the
 * levels above the one being optimised: cost literals heavier than the gap are then false, and a
 * level whose lower bound meets it is optimal without an answer set of this engine's own. So
 * after [optimize] returned true, the optimal answer set is the one in [shared].
 */
internal class CoreGuided(private val engine: Engine, private val shared: SharedBound? = null) {
    private val sat = engine.sat

    /** The optimal (raw) cost of the levels optimised so far. */
    private val optima = LongArray(engine.levelCount)

    /** The cost of the best shared answer set at [level], if it is optimal at all the levels above. */
    private fun sharedUpperBound(level: Int): Long {
        val cost = shared?.model?.rawCost ?: return Long.MAX_VALUE
        for (i in 0 until level) if (cost[i] != optima[i]) return Long.MAX_VALUE
        return cost[level]
    }

    /** A cost literal of the level being optimised, with its remaining weight. */
    private class Soft(val lit: Int, var weight: Long) {
        /** The counter outputs this literal stands for, expanded when it is part of a core. */
        val outputs = ArrayList<Output>(0)
    }

    /** The cost literal `at least [bound] of [core] are true`, of weight [weight]. */
    private class Output(val core: IntArray, val bound: Int, val weight: Long)

    /**
     * After [optimize]: the remaining cost literals of the last level, negated. The optimal answer
     * sets are the models of the solver under these assumptions.
     */
    var assumptions: IntArray = IntArray(0)
        private set

    /**
     * Optimises all levels. Returns false if there is no answer set; otherwise the solver holds
     * an optimal answer set.
     */
    fun optimize(): Boolean {
        if (engine.levelCount == 0) return sat.solve().also { if (it) shared?.offer(engine.model()) }
        for (level in 0 until engine.levelCount) {
            if (level > 0) {
                // The optimum of the levels above is fixed from now on.
                sat.backtrackToRoot()
                for (l in assumptions) sat.addClause(intArrayOf(l))
            }
            if (!optimize(level)) return false
        }
        return true
    }

    private fun optimize(level: Int): Boolean {
        val softs = LinkedHashMap<Int, Soft>()
        fun add(lit: Int, weight: Long): Soft = softs.getOrPut(lit) { Soft(lit, 0) }.also { it.weight += weight }
        fun addOutput(core: IntArray, bound: Int, weight: Long) {
            add(engine.atLeast(core, bound), weight).outputs += Output(core, bound, weight)
        }

        for ((lit, w) in engine.costLiterals(level)) add(lit, w)
        var lowerBound = 0L
        var upperBound = Long.MAX_VALUE
        // Stratification: only cost literals of weight >= threshold are assumed; the threshold drops
        // to the next weight whenever the assumptions hold, until every cost literal is assumed.
        var threshold = softs.values.maxOfOrNull { it.weight } ?: 0L
        while (true) {
            if (shared != null) {
                // Never above this engine's own upper bound, since its answer sets are offered to [shared].
                val foreign = sharedUpperBound(level)
                // The best shared answer set meets the lower bound: the level is optimal.
                if (foreign == lowerBound) break
                if (foreign < upperBound) {
                    upperBound = foreign
                    sat.backtrackToRoot()
                    for (s in softs.values) if (s.weight > upperBound - lowerBound) sat.addClause(intArrayOf(negate(s.lit)))
                }
            }
            assumptions = softs.values.filter { it.weight > 0 && it.weight >= threshold }.map { negate(it.lit) }.toIntArray()
            if (sat.solve(assumptions)) {
                shared?.offer(engine.model())
                val cost = engine.rawCost()[level]
                if (cost == lowerBound) break
                check(cost > lowerBound) { "core-guided optimisation: the cost is below the lower bound" }
                upperBound = minOf(upperBound, cost)
                threshold = softs.values.filter { it.weight in 1 until threshold }.maxOfOrNull { it.weight }
                    ?: error("core-guided optimisation: all cost literals hold, but the cost exceeds the lower bound")
                // A cost literal heavier than the gap between the bounds is false in every optimal answer set.
                sat.backtrackToRoot()
                for (s in softs.values) if (s.weight > upperBound - lowerBound) sat.addClause(intArrayOf(negate(s.lit)))
                continue
            }
            val failed = sat.failedAssumptions
            if (failed.isEmpty()) return false
            val core = failed.map { softs.getValue(negate(it)) }
            val m = core.minOf { it.weight }
            lowerBound += m
            val expand = ArrayList<Output>()
            for (s in core) {
                s.weight -= m
                expand += s.outputs
                s.outputs.clear()
            }
            for (o in expand) if (o.bound < o.core.size) addOutput(o.core, o.bound + 1, o.weight)
            if (core.size > 1) addOutput(IntArray(core.size) { core[it].lit }, 2, m)
        }
        optima[level] = lowerBound
        // The answer set found is optimal; so is every answer set in which all cost literals left are false.
        assumptions = softs.values.filter { it.weight > 0 }.map { negate(it.lit) }.toIntArray()
        return true
    }
}
