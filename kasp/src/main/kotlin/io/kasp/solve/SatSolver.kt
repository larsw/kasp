package io.kasp.solve

import io.kasp.util.IntList
import kotlin.math.pow

// Literal encoding: variable v >= 1, positive literal 2v, negative literal 2v+1.
internal fun posLit(v: Int): Int = v shl 1
internal fun negLit(v: Int): Int = (v shl 1) or 1
internal fun negate(lit: Int): Int = lit xor 1
internal fun varOf(lit: Int): Int = lit shr 1
internal fun isNegative(lit: Int): Boolean = lit and 1 == 1

internal const val TRUE: Int = 1
internal const val FALSE: Int = -1
internal const val UNDEF: Int = 0

private val NO_LITERALS = IntArray(0)

/** A clause; also used as the reason of propagated literals. */
internal class Clause(@JvmField var lits: IntArray, @JvmField val learnt: Boolean) {
    @JvmField var activity: Double = 0.0
    @JvmField var removed: Boolean = false
}

/** Custom propagation, woken up whenever one of its registered variables is assigned. */
internal fun interface Propagator {
    /** Propagates via [SatSolver.imply]; returns a falsified clause on conflict. */
    fun propagate(solver: SatSolver): Clause?
}

/**
 * Checks run at every propagation fixpoint. Returned clauses are added to the solver; they may
 * be conflicting or unit under the current assignment (e.g. loop nogoods).
 */
internal fun interface Theory {
    fun check(solver: SatSolver, total: Boolean): List<IntArray>
}

/**
 * Search parameters of [SatSolver]. The defaults are the production settings; tests use small
 * values so that restarts, learnt clause deletion and activity rescaling happen on small inputs.
 *
 * @property restartBase conflicts per unit of the Luby restart sequence
 * @property initialMaxLearnts learnt clauses kept (beyond the trail) before the first deletion
 * @property varActivityLimit variable activity at which all variable activities are rescaled
 * @property clauseActivityLimit clause activity at which all learnt clause activities are rescaled
 */
internal data class SatTuning(
    val restartBase: Int = 100,
    val initialMaxLearnts: Double = 4000.0,
    val varActivityLimit: Double = 1e100,
    val clauseActivityLimit: Double = 1e20,
) {
    companion object {
        val DEFAULT: SatTuning = SatTuning()
    }
}

/**
 * Conflict-driven clause learning SAT solver: two watched literals, first-UIP learning with
 * clause minimisation, VSIDS with phase saving, Luby restarts and learnt clause deletion.
 * [solve] can be called repeatedly; [blockDecisions] supports model enumeration.
 *
 * [solve] with assumptions works as in MiniSat: the assumption literals are the first decisions,
 * one decision level each (an empty level when an assumption is already true), and are never
 * added as clauses, so every learnt clause stays valid under any other set of assumptions. When
 * the assumptions cannot all hold, [failedAssumptions] is a subset of them that cannot either.
 */
internal class SatSolver(
    private val tuning: SatTuning = SatTuning.DEFAULT,
    /** Plain counters, bumped on the search paths. */
    val counters: SolverCounters = SolverCounters(),
) {
    private var numVars: Int = 0

    /** Number of variables created so far. */
    val variableCount: Int get() = numVars

    /** Number of original (non-learnt) clauses stored. */
    val clauseCount: Int get() = clauses.size

    private var assigns = ByteArray(16)
    private var levels = IntArray(16)
    private var reasons = arrayOfNulls<Clause>(16)
    private var activity = DoubleArray(16)
    private var preferNegative = BooleanArray(16)
    private var seen = BooleanArray(16)
    private var watches = arrayOfNulls<ArrayList<Clause>>(32)
    private var propagators = arrayOfNulls<ArrayList<Propagator>>(16)

    private val trail = IntList(64)
    private val trailLim = IntList(16)
    private var qhead = 0

    private val clauses = ArrayList<Clause>()
    private val learnts = ArrayList<Clause>()
    private val heap = VarHeap()

    private var varInc = 1.0
    private var clauseInc = 1.0
    private var maxLearnts = tuning.initialMaxLearnts
    private var restarts = 0

    var theory: Theory? = null

    private var assumptions: IntArray = NO_LITERALS

    /**
     * After [solve] with assumptions returned false: assumptions that cannot all be true together
     * (in any model of the clauses), found by MiniSat's `analyzeFinal`. Empty when the clauses
     * alone are unsatisfiable ([ok] is then false).
     */
    var failedAssumptions: IntArray = NO_LITERALS
        private set

    /** False once the clause set is known to be unsatisfiable. */
    var ok: Boolean = true
        private set

    val decisionLevel: Int get() = trailLim.size

    // ------------------------------------------------------------------------------------------
    // Variables and values
    // ------------------------------------------------------------------------------------------

    fun newVar(preferFalse: Boolean = true): Int {
        val v = ++numVars
        if (v >= assigns.size) grow(maxOf(v + 1, assigns.size * 2))
        preferNegative[v] = preferFalse
        heap.insert(v)
        return v
    }

    private fun grow(n: Int) {
        assigns = assigns.copyOf(n)
        levels = levels.copyOf(n)
        reasons = reasons.copyOf(n)
        activity = activity.copyOf(n)
        preferNegative = preferNegative.copyOf(n)
        seen = seen.copyOf(n)
        propagators = propagators.copyOf(n)
        watches = watches.copyOf(2 * n)
        heap.grow(n)
    }

    fun value(lit: Int): Int {
        val a = assigns[varOf(lit)].toInt()
        return if (isNegative(lit)) -a else a
    }

    fun isTrue(lit: Int): Boolean = value(lit) == TRUE
    fun isFalse(lit: Int): Boolean = value(lit) == FALSE
    fun modelValue(v: Int): Boolean = assigns[v].toInt() == TRUE

    private fun watchList(lit: Int): ArrayList<Clause> =
        watches[lit] ?: ArrayList<Clause>(4).also { watches[lit] = it }

    // ------------------------------------------------------------------------------------------
    // Clauses and propagators
    // ------------------------------------------------------------------------------------------

    /** Adds a permanent clause; only valid at decision level 0. Returns false if UNSAT. */
    fun addClause(input: IntArray): Boolean {
        check(decisionLevel == 0) { "addClause requires decision level 0" }
        if (!ok) return false
        val lits = normalize(input) ?: return true
        val pruned = lits.filter { value(it) != FALSE }
        if (pruned.any { value(it) == TRUE }) return true
        when (pruned.size) {
            0 -> ok = false
            1 -> {
                uncheckedEnqueue(pruned[0], null)
                if (propagate() != null) ok = false
            }
            else -> attach(Clause(pruned.toIntArray(), learnt = false)).also { clauses += it }
        }
        return ok
    }

    /** Sorted, duplicate-free literals, or null for a tautology. */
    internal fun normalize(input: IntArray): IntArray? {
        val sorted = input.copyOf()
        sorted.sort()
        var n = 0
        for (l in sorted) {
            if (n > 0) {
                val prev = sorted[n - 1]
                if (l == prev) continue
                if (l == negate(prev)) return null
            }
            sorted[n++] = l
        }
        return if (n == sorted.size) sorted else sorted.copyOf(n)
    }

    private fun attach(c: Clause): Clause {
        watchList(c.lits[0]).add(c)
        watchList(c.lits[1]).add(c)
        return c
    }

    fun addPropagator(p: Propagator, vars: IntArray) {
        for (v in vars.distinct()) {
            (propagators[v] ?: ArrayList<Propagator>(2).also { propagators[v] = it }).add(p)
        }
        if (decisionLevel == 0 && ok) {
            if (p.propagate(this) != null || propagate() != null) ok = false
        }
    }

    /**
     * Makes [lit] true with the given reason clause (which must contain [lit]; all its other
     * literals must be false). Returns a conflict clause if [lit] is already false.
     */
    fun imply(lit: Int, reason: IntArray): Clause? = when (value(lit)) {
        TRUE -> null
        FALSE -> Clause(reason, learnt = false)
        else -> {
            uncheckedEnqueue(lit, Clause(reason, learnt = false))
            null
        }
    }

    private fun uncheckedEnqueue(lit: Int, reason: Clause?) {
        val v = varOf(lit)
        assigns[v] = (if (isNegative(lit)) FALSE else TRUE).toByte()
        levels[v] = decisionLevel
        reasons[v] = reason
        trail.add(lit)
    }

    // ------------------------------------------------------------------------------------------
    // Propagation
    // ------------------------------------------------------------------------------------------

    private fun propagate(): Clause? {
        while (qhead < trail.size) {
            val p = trail[qhead++]
            val falseLit = negate(p)
            val ws = watches[falseLit]
            if (ws != null) {
                var i = 0
                var j = 0
                val n = ws.size
                var conflict: Clause? = null
                while (i < n) {
                    val c = ws[i++]
                    if (c.removed) continue
                    val lits = c.lits
                    if (lits[0] == falseLit) {
                        lits[0] = lits[1]; lits[1] = falseLit
                    }
                    val first = lits[0]
                    if (value(first) == TRUE) {
                        ws[j++] = c; continue
                    }
                    var moved = false
                    for (k in 2 until lits.size) {
                        if (value(lits[k]) != FALSE) {
                            lits[1] = lits[k]; lits[k] = falseLit
                            watchList(lits[1]).add(c)
                            moved = true
                            break
                        }
                    }
                    if (moved) continue
                    ws[j++] = c
                    if (value(first) == FALSE) {
                        conflict = c
                        while (i < n) ws[j++] = ws[i++]
                    } else {
                        uncheckedEnqueue(first, c)
                    }
                }
                if (j < ws.size) ws.subList(j, ws.size).clear()
                if (conflict != null) {
                    qhead = trail.size
                    return conflict
                }
            }
            val props = propagators[varOf(p)]
            if (props != null) {
                for (k in props.indices) {
                    val c = props[k].propagate(this)
                    if (c != null) {
                        qhead = trail.size
                        return c
                    }
                }
            }
        }
        return null
    }

    // ------------------------------------------------------------------------------------------
    // Conflict analysis
    // ------------------------------------------------------------------------------------------

    private fun maxLevel(lits: IntArray): Int {
        var m = 0
        for (l in lits) if (levels[varOf(l)] > m) m = levels[varOf(l)]
        return m
    }

    /** Learns from a falsified clause; returns false if the conflict is at level 0. */
    private fun handleConflict(conflict: Clause): Boolean {
        counters.conflicts++
        val lvl = maxLevel(conflict.lits)
        if (lvl == 0) {
            ok = false; return false
        }
        if (lvl < decisionLevel) backtrack(lvl)
        val learnt = analyze(conflict)
        val btLevel = if (learnt.size > 1) levels[varOf(learnt[1])] else 0
        backtrack(btLevel)
        if (learnt.size == 1) {
            counters.learntClauses++
            uncheckedEnqueue(learnt[0], null)
        } else {
            val c = Clause(learnt, learnt = true)
            attach(c)
            keepLearnt(c)
            bumpClause(c)
            uncheckedEnqueue(learnt[0], c)
        }
        varInc /= 0.95
        clauseInc /= 0.999
        return true
    }

    private fun analyze(conflict: Clause): IntArray {
        val learnt = IntList(16)
        learnt.add(0)
        var pathCount = 0
        var p = -1
        var confl: Clause = conflict
        var index = trail.size - 1
        while (true) {
            if (confl.learnt) bumpClause(confl)
            for (q in confl.lits) {
                val v = varOf(q)
                if (p != -1 && v == varOf(p)) continue
                if (!seen[v] && levels[v] > 0) {
                    seen[v] = true
                    bumpVar(v)
                    if (levels[v] >= decisionLevel) pathCount++ else learnt.add(q)
                }
            }
            while (!seen[varOf(trail[index])]) index--
            p = trail[index]
            index--
            seen[varOf(p)] = false
            pathCount--
            if (pathCount <= 0) break
            confl = reasons[varOf(p)] ?: error("missing reason during conflict analysis")
        }
        learnt[0] = negate(p)

        // Remove literals implied by other literals of the clause (local minimisation).
        val toClear = learnt.toIntArray()
        var j = 1
        for (i in 1 until learnt.size) {
            val q = learnt[i]
            val r = reasons[varOf(q)]
            val redundant = r != null && r.lits.all { l ->
                varOf(l) == varOf(q) || seen[varOf(l)] || levels[varOf(l)] == 0
            }
            if (!redundant) learnt[j++] = q
        }
        learnt.shrinkTo(j)
        for (l in toClear) seen[varOf(l)] = false

        // Put the literal with the highest level (after the asserting one) at position 1.
        if (learnt.size > 1) {
            var best = 1
            for (i in 2 until learnt.size) if (levels[varOf(learnt[i])] > levels[varOf(learnt[best])]) best = i
            val tmp = learnt[1]; learnt[1] = learnt[best]; learnt[best] = tmp
        }
        return learnt.toIntArray()
    }

    private fun bumpVar(v: Int) {
        activity[v] += varInc
        if (activity[v] > tuning.varActivityLimit) {
            val scale = 1 / tuning.varActivityLimit
            for (i in 1..numVars) activity[i] *= scale
            varInc *= scale
        }
        heap.increased(v)
    }

    private fun bumpClause(c: Clause) {
        c.activity += clauseInc
        if (c.activity > tuning.clauseActivityLimit) {
            val scale = 1 / tuning.clauseActivityLimit
            for (l in learnts) l.activity *= scale
            clauseInc *= scale
        }
    }

    // ------------------------------------------------------------------------------------------
    // Clauses added during search
    // ------------------------------------------------------------------------------------------

    /**
     * Adds a clause produced by the theory at the current (arbitrary) decision level, keeping
     * the watch invariants: it may be satisfied, unit (then propagated) or conflicting (then
     * analysed). Returns false if unsatisfiability was established.
     */
    fun addTheoryClause(input: IntArray): Boolean {
        if (!ok) return false
        val lits = normalize(input) ?: return true
        if (lits.isEmpty()) {
            ok = false; return false
        }
        // Order: two watch literals first (non-false, else false with the highest levels).
        var nonFalse = 0
        var maxFalseLevel = 0
        var w0 = -1 // first watch candidate index
        var w1 = -1 // second watch candidate index
        var f0 = -1 // false literal with the highest level
        var f1 = -1 // false literal with the second highest level
        for (i in lits.indices) {
            val l = lits[i]
            if (value(l) != FALSE) {
                nonFalse++
                if (w0 < 0) w0 = i else if (w1 < 0) w1 = i
            } else {
                val lv = levels[varOf(l)]
                if (f0 < 0 || lv > levels[varOf(lits[f0])]) {
                    f1 = f0; f0 = i
                } else if (f1 < 0 || lv > levels[varOf(lits[f1])]) {
                    f1 = i
                }
            }
        }
        if (f0 >= 0) maxFalseLevel = levels[varOf(lits[f0])]
        if (w0 < 0) { w0 = f0; w1 = f1 } else if (w1 < 0) w1 = f0
        val ordered = IntArray(lits.size)
        ordered[0] = lits[w0]
        if (lits.size > 1) {
            ordered[1] = lits[w1]
            // Remaining literals: non-false ones first, so replacement watches are found early.
            var k = 2
            for (i in lits.indices) if (i != w0 && i != w1 && value(lits[i]) != FALSE) ordered[k++] = lits[i]
            // False ones by decreasing level (stable), packed into longs to avoid boxing.
            val rest = LongArray(lits.size - k)
            var m = 0
            for (i in lits.indices) {
                if (i != w0 && i != w1 && value(lits[i]) == FALSE) {
                    rest[m++] = ((Int.MAX_VALUE - levels[varOf(lits[i])]).toLong() shl 32) or i.toLong()
                }
            }
            java.util.Arrays.sort(rest, 0, m)
            for (j in 0 until m) ordered[k++] = lits[(rest[j] and 0xffffffffL).toInt()]
        }

        if (nonFalse == 0) {
            if (ordered.size == 1) {
                // A unit nogood that is violated: backtrack to the root and assert it.
                backtrack(0)
                if (value(ordered[0]) == FALSE) {
                    ok = false; return false
                }
                uncheckedEnqueue(ordered[0], null)
                return true
            }
            val c = attach(Clause(ordered, learnt = true))
            keepLearnt(c)
            return handleConflict(c)
        }
        if (nonFalse == 1) {
            val l = ordered[0]
            val trueAbove = value(l) == TRUE && levels[varOf(l)] > maxFalseLevel
            if (value(l) == UNDEF || trueAbove) {
                if (maxFalseLevel < decisionLevel) backtrack(maxFalseLevel)
                if (ordered.size == 1) {
                    if (decisionLevel > 0) backtrack(0)
                    uncheckedEnqueue(l, null)
                    return true
                }
                val c = attach(Clause(ordered, learnt = true))
                keepLearnt(c)
                uncheckedEnqueue(l, c)
                return true
            }
        }
        if (ordered.size == 1) {
            // Satisfied unit clause (true literal): make it a root-level fact when possible.
            if (levels[varOf(ordered[0])] == 0) return true
            backtrack(0)
            uncheckedEnqueue(ordered[0], null)
            return true
        }
        keepLearnt(attach(Clause(ordered, learnt = true)))
        return true
    }

    /**
     * Excludes the current model by adding the negation of its decisions (assumptions included)
     * and backjumping. Returns false if there are no decisions (so no further models exist).
     */
    fun blockDecisions(): Boolean {
        // Decisions from the highest level down; levels of assumptions that were already true are empty.
        val k = decisionLevel
        val decisions = IntList(k)
        for (i in k - 1 downTo 0) {
            val end = if (i + 1 < k) trailLim[i + 1] else trail.size
            if (trailLim[i] < end) decisions.add(negate(trail[trailLim[i]]))
        }
        if (decisions.isEmpty()) {
            ok = false; return false
        }
        val lits = decisions.toIntArray()
        if (lits.size == 1) {
            backtrack(0)
            uncheckedEnqueue(lits[0], null)
            return true
        }
        backtrack(levels[varOf(lits[0])] - 1)
        val c = attach(Clause(lits, learnt = false))
        clauses += c
        uncheckedEnqueue(lits[0], c)
        return true
    }

    /** Backtracks to decision level 0, for example to add clauses after a model was found. */
    fun backtrackToRoot() = backtrack(0)

    // ------------------------------------------------------------------------------------------
    // Search
    // ------------------------------------------------------------------------------------------

    private fun keepLearnt(c: Clause) {
        learnts += c
        counters.learntClauses++
    }

    private enum class Status { SAT, UNSAT, FAILED_ASSUMPTIONS, RESTART }

    private fun newDecisionLevel() = trailLim.add(trail.size)

    private fun backtrack(level: Int) {
        if (decisionLevel <= level) return
        val stop = trailLim[level]
        for (i in trail.size - 1 downTo stop) {
            val v = varOf(trail[i])
            preferNegative[v] = assigns[v].toInt() == FALSE
            assigns[v] = 0
            reasons[v] = null
            if (!heap.contains(v)) heap.insert(v)
        }
        trail.shrinkTo(stop)
        trailLim.shrinkTo(level)
        qhead = trail.size
    }

    /** Finds the next model. Returns false when no (further) model exists. */
    fun solve(): Boolean = solve(NO_LITERALS)

    /**
     * Finds the next model in which all [assumptions] are true. Returns false when there is none;
     * [failedAssumptions] then tells which assumptions are to blame. A call with assumptions (or
     * after one) starts from decision level 0; without, it continues from the current assignment,
     * as model enumeration with [blockDecisions] expects.
     */
    fun solve(assumptions: IntArray): Boolean {
        failedAssumptions = NO_LITERALS
        if (!ok) return false
        if (assumptions.isNotEmpty() || this.assumptions.isNotEmpty()) backtrack(0)
        this.assumptions = assumptions
        while (true) {
            when (search((luby(restarts) * tuning.restartBase).toInt())) {
                Status.SAT -> return true
                Status.UNSAT -> {
                    ok = false; return false
                }
                Status.FAILED_ASSUMPTIONS -> {
                    backtrack(0)
                    return false
                }
                Status.RESTART -> {
                    restarts++
                    counters.restarts++
                    backtrack(0)
                }
            }
        }
    }

    private fun search(maxConflicts: Int): Status {
        var local = 0
        while (true) {
            val conflict = propagate()
            if (conflict != null) {
                local++
                if (!handleConflict(conflict)) return Status.UNSAT
                continue
            }
            val total = trail.size == numVars
            val th = theory
            if (th != null) {
                val extra = th.check(this, total)
                if (extra.isNotEmpty()) {
                    for (c in extra) if (!addTheoryClause(c)) return Status.UNSAT
                    continue
                }
            }
            // The assumptions come first, at levels 1..assumptions.size, so every decision below the
            // current level is an assumption while they are being placed.
            var next = -1
            while (decisionLevel < assumptions.size) {
                val p = assumptions[decisionLevel]
                when (value(p)) {
                    TRUE -> newDecisionLevel()
                    FALSE -> {
                        failedAssumptions = analyzeFinal(p)
                        return Status.FAILED_ASSUMPTIONS
                    }
                    else -> {
                        next = p
                        break
                    }
                }
            }
            if (next < 0) {
                if (total) return Status.SAT
                if (local >= maxConflicts) return Status.RESTART
                if (learnts.size - trail.size >= maxLearnts) reduceLearnts()
                val v = pickBranchVar()
                counters.decisions++
                next = if (preferNegative[v]) negLit(v) else posLit(v)
            }
            newDecisionLevel()
            uncheckedEnqueue(next, null)
        }
    }

    /**
     * The assumptions that imply the falsity of the assumption [p] (and [p] itself), by walking the
     * implication graph back from `¬p` to the decisions, which are all assumptions at this point.
     */
    private fun analyzeFinal(p: Int): IntArray {
        val out = IntList()
        out.add(p)
        if (decisionLevel == 0) return out.toIntArray()
        seen[varOf(p)] = true
        for (i in trail.size - 1 downTo trailLim[0]) {
            val x = varOf(trail[i])
            if (!seen[x]) continue
            val r = reasons[x]
            if (r == null) {
                out.add(trail[i])
            } else {
                for (l in r.lits) if (varOf(l) != x && levels[varOf(l)] > 0) seen[varOf(l)] = true
            }
            seen[x] = false
        }
        seen[varOf(p)] = false
        return out.toIntArray()
    }

    private fun pickBranchVar(): Int {
        while (heap.size > 0) {
            val v = heap.removeMax()
            if (assigns[v].toInt() == UNDEF) return v
        }
        error("no unassigned variable although assignment is partial")
    }

    private fun reduceLearnts() {
        learnts.removeAll { it.removed }
        learnts.sortBy { it.activity }
        val limit = learnts.size / 2
        var removed = 0
        for (c in learnts) {
            if (removed >= limit) break
            val locked = reasons[varOf(c.lits[0])] === c && value(c.lits[0]) == TRUE
            if (!locked && c.lits.size > 2) {
                c.removed = true
                removed++
            }
        }
        learnts.removeAll { it.removed }
        maxLearnts *= 1.1
    }

    private fun luby(i: Int): Double {
        var size = 1
        var seq = 0
        while (size < i + 1) {
            seq++; size = 2 * size + 1
        }
        var x = i
        var s = size
        var q = seq
        while (s - 1 != x) {
            s = (s - 1) shr 1
            q--
            x %= s
        }
        return 2.0.pow(q)
    }

    // ------------------------------------------------------------------------------------------
    // Activity heap
    // ------------------------------------------------------------------------------------------

    private inner class VarHeap {
        private var heap = IntArray(16)
        private var indices = IntArray(16) { -1 }
        var size = 0
            private set

        fun grow(n: Int) {
            if (n > indices.size) {
                val old = indices.size
                indices = indices.copyOf(n)
                for (i in old until n) indices[i] = -1
            }
            if (n > heap.size) heap = heap.copyOf(n)
        }

        fun contains(v: Int): Boolean = v < indices.size && indices[v] >= 0

        fun insert(v: Int) {
            if (v >= indices.size) grow(maxOf(v + 1, indices.size * 2))
            if (size >= heap.size) heap = heap.copyOf(heap.size * 2)
            heap[size] = v
            indices[v] = size
            size++
            up(size - 1)
        }

        fun increased(v: Int) {
            if (contains(v)) up(indices[v])
        }

        fun removeMax(): Int {
            val top = heap[0]
            size--
            heap[0] = heap[size]
            indices[heap[0]] = 0
            indices[top] = -1
            if (size > 0) down(0)
            return top
        }

        private fun up(start: Int) {
            var i = start
            val v = heap[i]
            while (i > 0) {
                val parent = (i - 1) shr 1
                if (activity[heap[parent]] >= activity[v]) break
                heap[i] = heap[parent]
                indices[heap[i]] = i
                i = parent
            }
            heap[i] = v
            indices[v] = i
        }

        private fun down(start: Int) {
            var i = start
            val v = heap[i]
            while (true) {
                val l = 2 * i + 1
                if (l >= size) break
                val r = l + 1
                val child = if (r < size && activity[heap[r]] > activity[heap[l]]) r else l
                if (activity[heap[child]] <= activity[v]) break
                heap[i] = heap[child]
                indices[heap[i]] = i
                i = child
            }
            heap[i] = v
            indices[v] = i
        }
    }
}

/**
 * `head <-> sum of weights of true lits >= bound`, with non-negative weights. Propagates in
 * both directions and produces explanation clauses for conflict analysis.
 */
internal class WeightConstraint(
    private val head: Int,
    private val lits: IntArray,
    private val weights: LongArray,
    private val bound: Long,
) : Propagator {

    val variables: IntArray get() = (lits.map(::varOf) + varOf(head)).distinct().toIntArray()

    override fun propagate(solver: SatSolver): Clause? {
        var sumTrue = 0L
        var sumPossible = 0L
        for (i in lits.indices) {
            when (solver.value(lits[i])) {
                TRUE -> {
                    sumTrue += weights[i]; sumPossible += weights[i]
                }
                UNDEF -> sumPossible += weights[i]
            }
        }
        val hv = solver.value(head)
        when {
            sumTrue >= bound -> if (hv != TRUE) return solver.imply(head, reasonTrue(solver, head))
            sumPossible < bound -> if (hv != FALSE) return solver.imply(negate(head), reasonFalse(solver, negate(head)))
            hv == TRUE -> for (i in lits.indices) {
                if (solver.value(lits[i]) == UNDEF && sumPossible - weights[i] < bound) {
                    solver.imply(lits[i], reasonFalse(solver, lits[i], negate(head)))?.let { return it }
                }
            }
            hv == FALSE -> for (i in lits.indices) {
                if (solver.value(lits[i]) == UNDEF && sumTrue + weights[i] >= bound) {
                    solver.imply(negate(lits[i]), reasonTrue(solver, negate(lits[i]), head))?.let { return it }
                }
            }
        }
        return null
    }

    /** `implied ∨ extra ∨ ¬(true lits)`: the true literals force the implication. */
    private fun reasonTrue(solver: SatSolver, implied: Int, extra: Int = -1): IntArray {
        val out = IntList(lits.size + 2)
        out.add(implied)
        if (extra >= 0) out.add(extra)
        for (l in lits) if (solver.value(l) == TRUE) out.add(negate(l))
        return out.toIntArray()
    }

    /** `implied ∨ extra ∨ (false lits)`: the false literals force the implication. */
    private fun reasonFalse(solver: SatSolver, implied: Int, extra: Int = -1): IntArray {
        val out = IntList(lits.size + 2)
        out.add(implied)
        if (extra >= 0) out.add(extra)
        for (l in lits) if (solver.value(l) == FALSE) out.add(l)
        return out.toIntArray()
    }
}
