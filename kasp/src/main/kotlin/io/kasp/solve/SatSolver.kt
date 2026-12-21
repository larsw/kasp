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

private const val TRUE_BYTE: Byte = 1
private const val FALSE_BYTE: Byte = -1

// Clause arena: a clause reference (cref) is the offset of the clause's header in the arena; the
// header is followed by the literals. The first two literals are the watched ones.
private const val HEADER = 3
private const val SIZE = 0 // number of literals
private const val FLAGS = 1 // LEARNT, REMOVED, and the LBD from bit LBD_SHIFT on
private const val ACTIVITY = 2 // learnt clause activity, as float bits
private const val LEARNT = 1
private const val REMOVED = 2
private const val LBD_SHIFT = 2
private const val MAX_LBD = Int.MAX_VALUE ushr LBD_SHIFT

/** Learnt clauses with an LBD of at most this (and all units and binary clauses) go to the [ClauseExchange]. */
private const val SHARED_LBD = 2

// Reason of an assigned variable: a cref, or one of these.
private const val NO_REASON = -1
private const val EXT_REASON = -2 // a propagator's reason, kept in extReasons

// Result of propagate: a cref of a falsified clause, or one of these.
private const val NO_CONFLICT = -1
private const val EXT_CONFLICT = -3 // a propagator's falsified clause, kept in extConflict

/** Custom propagation, woken up whenever one of its registered variables is assigned. */
internal fun interface Propagator {
    /** Propagates via [SatSolver.imply]; returns the literals of a falsified clause on conflict. */
    fun propagate(solver: SatSolver): IntArray?
}

/**
 * Checks run at every propagation fixpoint. Returned clauses are added to the solver; they may
 * be conflicting or unit under the current assignment (e.g. loop nogoods). A check may also
 * make literals true with [SatSolver.imply] instead (e.g. the atoms of an unfounded set); the
 * solver then propagates them before it decides anything. A check may rely on the assignment
 * being at a propagation fixpoint: it is only called when no propagation is pending, and
 * [Unfounded] assumes that a false atom in a rule body has already made the rule's support
 * literal false.
 */
internal fun interface Theory {
    fun check(solver: SatSolver, total: Boolean): List<IntArray>
}

/** When [SatSolver] restarts. */
internal enum class RestartPolicy {
    /** After [SatTuning.restartBase] times the next number of the Luby sequence of conflicts. */
    LUBY,

    /**
     * Glucose's dynamic restarts (Audemard and Simon, IJCAI 2009 and CP 2012): when the average
     * LBD of the last 50 learnt clauses exceeds the average of all by a quarter (0.8 times the
     * former is above the latter); postponed while the trail is much longer than usual.
     */
    GLUCOSE,
}

/** The value a variable gets when it is decided for the first time (later: the value it had last). */
internal enum class InitialPhase {
    /** The value asked for when the variable was created ([SatSolver.newVar]). */
    HINT,
    FALSE,
    TRUE,

    /** A value drawn from [SatTuning.seed]. */
    RANDOM,
}

/**
 * A request to stop searching, shared by the threads of a parallel run. A solver polls
 * [requested] at every conflict and every decision; nothing is ever interrupted or stopped from
 * the outside. A cancellation with a [parent] is also requested when its parent is.
 */
internal class Cancellation(private val parent: Cancellation? = null) {
    @Volatile
    private var flag = false

    val requested: Boolean get() = flag || (parent != null && parent.requested)

    fun request() {
        flag = true
    }
}

/**
 * Exchange of short learnt clauses between the solvers of a portfolio. All solvers must hold the
 * same variables and clauses that are equivalent with respect to the models searched for; then a
 * clause learnt by one is implied by the clauses of every other one. [export] is called for each
 * such clause when it is learnt, [poll] at decision level 0 until it returns null.
 */
internal interface ClauseExchange {
    fun export(lits: IntArray, lbd: Int)
    fun poll(): IntArray?
}

/**
 * Search parameters of [SatSolver]. The defaults are the production settings; tests use small
 * values so that restarts, learnt clause deletion and activity rescaling happen on small inputs.
 *
 * @property restartBase conflicts per unit of the Luby restart sequence
 * @property initialMaxLearnts learnt clauses kept (beyond the trail) before the first deletion; the
 *   limit then grows by 7.5% of this after every deletion round (Glucose's arithmetic schedule:
 *   300 more with the default of 4000)
 * @property varActivityLimit variable activity at which all variable activities are rescaled
 * @property clauseActivityLimit clause activity at which all learnt clause activities are rescaled
 * @property glueLbd learnt clauses with an LBD of at most this are never deleted (Glucose's glue clauses)
 * @property restartPolicy when to restart; [restartBase] applies to [RestartPolicy.LUBY] only
 * @property seed seed of the solver's random choices; 0 means none are made: the initial variable
 *   activities are then all zero, otherwise tiny random values that only break ties
 * @property initialPhase the value a variable gets when it is first decided
 * @property randomDecisions share of the decisions that pick a random variable instead of the most active one
 * @property varDecay factor by which the activities of all variables decay at every conflict (VSIDS);
 *   the default decays more slowly than MiniSat's 0.95, which halved the conflicts on the larger
 *   Hamiltonian cycle benchmarks and changed none of the others
 */
internal data class SatTuning(
    val restartBase: Int = 100,
    val initialMaxLearnts: Double = 4000.0,
    val varActivityLimit: Double = 1e100,
    val clauseActivityLimit: Double = 1e20,
    val glueLbd: Int = 2,
    val restartPolicy: RestartPolicy = RestartPolicy.LUBY,
    val seed: Long = 0,
    val initialPhase: InitialPhase = InitialPhase.HINT,
    val randomDecisions: Double = 0.0,
    val varDecay: Double = 0.99,
) {
    companion object {
        val DEFAULT: SatTuning = SatTuning()
    }
}

/**
 * Conflict-driven clause learning SAT solver: two watched literals, first-UIP learning with
 * clause minimisation, VSIDS with phase saving, Luby restarts (or Glucose's dynamic restarts, see
 * [RestartPolicy]) and learnt clause deletion. [solve] can be called repeatedly; [blockDecisions]
 * supports model enumeration.
 *
 * Learnt clauses (and clauses from the [Theory]) get their LBD, the number of distinct decision
 * levels among their literals, when they are added. Deletion keeps binary clauses, clauses that
 * are the reason of an assignment and clauses with an LBD of at most [SatTuning.glueLbd], and
 * deletes the others by LBD (highest first), then by activity (lowest first), as Glucose does.
 *
 * The data structures follow MiniSat 2.2 and Glucose. All clauses live in one flat `int` arena
 * and are referred to by their offset. Every literal has two watch lists of primitive pairs: one
 * for clauses of three or more literals, where each watch carries a blocker literal of the clause
 * (while the blocker is true, the clause is not visited), and one for binary clauses, where the
 * watch carries the other literal, so that binary clauses propagate without touching the arena.
 *
 * [solve] with assumptions works as in MiniSat: the assumption literals are the first decisions,
 * one decision level each (an empty level when an assumption is already true), and are never
 * added as clauses, so every learnt clause stays valid under any other set of assumptions. When
 * the assumptions cannot all hold, [failedAssumptions] is a subset of them that cannot either.
 */
internal class SatSolver(
    private val tuning: SatTuning = SatTuning.DEFAULT,
    /** Plain counters, bumped on the search paths; replaced when a kept solver starts another run. */
    var counters: SolverCounters = SolverCounters(),
) {
    private var numVars: Int = 0

    /** Number of variables created so far. */
    val variableCount: Int get() = numVars

    /** Number of original (non-learnt) clauses stored. */
    var clauseCount: Int = 0
        private set

    // Per literal: its value (TRUE, FALSE or UNDEF as bytes).
    private var vals = ByteArray(32)

    // Per variable.
    private var levels = IntArray(16)
    private var reasons = IntArray(16) { NO_REASON }
    private var extReasons = arrayOfNulls<IntArray>(16)
    private var activity = DoubleArray(16)
    private var preferNegative = BooleanArray(16)
    private var seen = BooleanArray(16)
    private var propagators = arrayOfNulls<ArrayList<Propagator>>(16)

    // Per literal, visited when the literal becomes false: pairs (cref, blocker) for clauses of
    // three or more literals, and pairs (other literal, cref) for binary clauses.
    private var watches = arrayOfNulls<IntArray>(32)
    private var watchSizes = IntArray(32)
    private var binWatches = arrayOfNulls<IntArray>(32)
    private var binSizes = IntArray(32)

    // Clause storage.
    private var arena = IntArray(256)
    private var arenaTop = 0
    private var wasted = 0
    private val learnts = IntList(64)
    private var extConflict: IntArray = NO_LITERALS

    // LBD computation: a stamp per decision level.
    private var levelStamps = IntArray(16)
    private var stamp = 0

    private val trail = IntList(64)
    private val trailLim = IntList(16)
    private var qhead = 0

    private val heap = VarHeap()

    private var varInc = 1.0
    private var clauseInc = 1.0
    private var maxLearnts = tuning.initialMaxLearnts
    private var restarts = 0

    // Glucose restarts: LBDs of the last learnt clauses, trail sizes at the last conflicts, and the
    // sum of all LBDs over the conflicts counted.
    private val glucose = tuning.restartPolicy == RestartPolicy.GLUCOSE
    private val recentLbds = if (glucose) BoundedQueue(50) else null
    private val recentTrails = if (glucose) BoundedQueue(5000) else null
    private var lbdSum = 0L
    private var lbdConflicts = 0L

    /** Number of learnt clause deletion rounds so far. */
    var reductions: Int = 0
        private set

    /** Number of times the clause arena was compacted so far. */
    var compactions: Int = 0
        private set

    var theory: Theory? = null

    /**
     * Asks the [theory] only once all assumptions are placed, instead of after each of them. A check can cost
     * as much as the theory is large, so with many assumptions the calls add up to the product of the two.
     * The order of the answers may differ, so it is set only where that order is not fixed.
     */
    var assumeFirst: Boolean = false

    /** Polled during [solve]; once requested, [solve] returns false and [cancelled] is true. */
    var cancellation: Cancellation? = null

    /** Whether the last [solve] gave up because of its [cancellation]; its result then means nothing. */
    var cancelled: Boolean = false
        private set

    /** Where short learnt clauses go to and come from, if anywhere. */
    var exchange: ClauseExchange? = null

    /** Clauses taken from the [exchange] so far. */
    var imported: Long = 0
        private set

    private val random: java.util.SplittableRandom? =
        if (tuning.seed != 0L || tuning.initialPhase == InitialPhase.RANDOM || tuning.randomDecisions > 0.0) java.util.SplittableRandom(tuning.seed) else null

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
        if (v >= levels.size) grow(maxOf(v + 1, levels.size * 2))
        preferNegative[v] = when (tuning.initialPhase) {
            InitialPhase.HINT -> preferFalse
            InitialPhase.FALSE -> true
            InitialPhase.TRUE -> false
            InitialPhase.RANDOM -> random!!.nextBoolean()
        }
        if (tuning.seed != 0L) activity[v] = random!!.nextDouble() * 1e-6
        heap.insert(v)
        return v
    }

    private fun grow(n: Int) {
        val old = levels.size
        levels = levels.copyOf(n)
        reasons = reasons.copyOf(n)
        for (i in old until n) reasons[i] = NO_REASON
        extReasons = extReasons.copyOf(n)
        activity = activity.copyOf(n)
        preferNegative = preferNegative.copyOf(n)
        seen = seen.copyOf(n)
        propagators = propagators.copyOf(n)
        vals = vals.copyOf(2 * n)
        watches = watches.copyOf(2 * n)
        watchSizes = watchSizes.copyOf(2 * n)
        binWatches = binWatches.copyOf(2 * n)
        binSizes = binSizes.copyOf(2 * n)
        heap.grow(n)
    }

    fun value(lit: Int): Int = vals[lit].toInt()

    fun isTrue(lit: Int): Boolean = vals[lit] == TRUE_BYTE
    fun isFalse(lit: Int): Boolean = vals[lit] == FALSE_BYTE
    fun modelValue(v: Int): Boolean = vals[posLit(v)] == TRUE_BYTE

    // ------------------------------------------------------------------------------------------
    // Clause arena and watches
    // ------------------------------------------------------------------------------------------

    /** Stores a clause; [lbd] is ignored for original clauses. */
    private fun allocClause(lits: IntArray, learnt: Boolean, lbd: Int = 0): Int {
        val cr = arenaTop
        val top = cr + HEADER + lits.size
        if (top > arena.size) arena = arena.copyOf(maxOf(top, arena.size + (arena.size shr 1)))
        arena[cr + SIZE] = lits.size
        arena[cr + FLAGS] = if (learnt) LEARNT or (minOf(lbd, MAX_LBD) shl LBD_SHIFT) else 0
        arena[cr + ACTIVITY] = 0
        System.arraycopy(lits, 0, arena, cr + HEADER, lits.size)
        arenaTop = top
        return cr
    }

    private fun isLearnt(cr: Int): Boolean = arena[cr + FLAGS] and LEARNT != 0

    private fun lbdOf(cr: Int): Int = arena[cr + FLAGS] ushr LBD_SHIFT

    /**
     * Literal block distance: the number of distinct decision levels above 0 among the assigned
     * literals, plus one for each unassigned literal (which may yet get a level of its own).
     */
    private fun computeLbd(lits: IntArray): Int {
        if (decisionLevel >= levelStamps.size) levelStamps = levelStamps.copyOf(maxOf(decisionLevel + 1, levelStamps.size * 2))
        if (stamp == Int.MAX_VALUE) {
            levelStamps.fill(0); stamp = 0
        }
        val s = ++stamp
        var lbd = 0
        for (l in lits) {
            if (vals[l].toInt() == UNDEF) {
                lbd++; continue
            }
            val lv = levels[varOf(l)]
            if (lv > 0 && levelStamps[lv] != s) {
                levelStamps[lv] = s; lbd++
            }
        }
        return lbd
    }

    /** Watches the first two literals of the clause. */
    private fun attach(cr: Int): Int {
        val a = arena[cr + HEADER]
        val b = arena[cr + HEADER + 1]
        if (arena[cr + SIZE] == 2) {
            addBinWatch(a, b, cr)
            addBinWatch(b, a, cr)
        } else {
            addWatch(a, cr, b)
            addWatch(b, cr, a)
        }
        return cr
    }

    private fun addWatch(lit: Int, cr: Int, blocker: Int) {
        val n = watchSizes[lit]
        var ws = watches[lit]
        if (ws == null) {
            ws = IntArray(8); watches[lit] = ws
        } else if (n + 2 > ws.size) {
            ws = ws.copyOf(ws.size * 2); watches[lit] = ws
        }
        ws[n] = cr
        ws[n + 1] = blocker
        watchSizes[lit] = n + 2
    }

    private fun addBinWatch(lit: Int, other: Int, cr: Int) {
        val n = binSizes[lit]
        var ws = binWatches[lit]
        if (ws == null) {
            ws = IntArray(8); binWatches[lit] = ws
        } else if (n + 2 > ws.size) {
            ws = ws.copyOf(ws.size * 2); binWatches[lit] = ws
        }
        ws[n] = other
        ws[n + 1] = cr
        binSizes[lit] = n + 2
    }

    // ------------------------------------------------------------------------------------------
    // Clauses and propagators
    // ------------------------------------------------------------------------------------------

    /** Adds a permanent clause; only valid at decision level 0. Returns false if UNSAT. */
    fun addClause(input: IntArray): Boolean {
        check(decisionLevel == 0) { "addClause requires decision level 0" }
        if (!ok) return false
        val lits = normalize(input) ?: return true
        val pruned = IntList(lits.size)
        for (l in lits) {
            when (value(l)) {
                TRUE -> return true
                UNDEF -> pruned.add(l)
            }
        }
        when (pruned.size) {
            0 -> ok = false
            1 -> {
                uncheckedEnqueue(pruned[0], NO_REASON)
                if (propagate() != NO_CONFLICT) ok = false
            }
            else -> {
                attach(allocClause(pruned.toIntArray(), learnt = false))
                clauseCount++
            }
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

    fun addPropagator(p: Propagator, vars: IntArray) {
        for (v in vars.distinct()) {
            (propagators[v] ?: ArrayList<Propagator>(2).also { propagators[v] = it }).add(p)
        }
        if (decisionLevel == 0 && ok) {
            if (p.propagate(this) != null || propagate() != NO_CONFLICT) ok = false
        }
    }

    /**
     * Makes [lit] true with the given reason clause, whose literals other than [lit] must all be
     * false; [lit] itself may be left out of it, so that several literals can share one reason.
     * If [lit] is already false, returns [reason], which is then a falsified clause for the
     * propagator to return (and must contain [lit]).
     */
    fun imply(lit: Int, reason: IntArray): IntArray? = when (value(lit)) {
        TRUE -> null
        FALSE -> reason
        else -> {
            extReasons[varOf(lit)] = reason
            uncheckedEnqueue(lit, EXT_REASON)
            null
        }
    }

    private fun uncheckedEnqueue(lit: Int, reason: Int) {
        vals[lit] = TRUE_BYTE
        vals[lit xor 1] = FALSE_BYTE
        val v = lit shr 1
        levels[v] = decisionLevel
        reasons[v] = reason
        trail.add(lit)
    }

    // ------------------------------------------------------------------------------------------
    // Propagation
    // ------------------------------------------------------------------------------------------

    /** Unit propagation to a fixpoint. Returns a falsified clause (cref or [EXT_CONFLICT]) or [NO_CONFLICT]. */
    private fun propagate(): Int {
        val vals = vals
        while (qhead < trail.size) {
            val p = trail[qhead++]
            val falseLit = p xor 1

            // Binary clauses: the other literal is in the watch.
            val nb = binSizes[falseLit]
            if (nb > 0) {
                val bw = binWatches[falseLit]!!
                var k = 0
                while (k < nb) {
                    val other = bw[k]
                    val v = vals[other]
                    if (v != TRUE_BYTE) {
                        if (v == FALSE_BYTE) {
                            qhead = trail.size
                            return bw[k + 1]
                        }
                        uncheckedEnqueue(other, bw[k + 1])
                    }
                    k += 2
                }
            }

            // Longer clauses: watched literals at positions 0 and 1, falseLit moved to position 1.
            val n = watchSizes[falseLit]
            if (n > 0) {
                val ws = watches[falseLit]!!
                val arena = arena
                var i = 0
                var j = 0
                var conflict = NO_CONFLICT
                while (i < n) {
                    val cr = ws[i]
                    val blocker = ws[i + 1]
                    i += 2
                    if (vals[blocker] == TRUE_BYTE) {
                        ws[j] = cr; ws[j + 1] = blocker; j += 2
                        continue
                    }
                    val base = cr + HEADER
                    if (arena[base] == falseLit) {
                        arena[base] = arena[base + 1]; arena[base + 1] = falseLit
                    }
                    val first = arena[base]
                    if (first != blocker && vals[first] == TRUE_BYTE) {
                        ws[j] = cr; ws[j + 1] = first; j += 2
                        continue
                    }
                    val end = base + arena[cr + SIZE]
                    var k = base + 2
                    while (k < end && vals[arena[k]] == FALSE_BYTE) k++
                    if (k < end) {
                        val l = arena[k]
                        arena[base + 1] = l; arena[k] = falseLit
                        addWatch(l, cr, first)
                        continue
                    }
                    ws[j] = cr; ws[j + 1] = first; j += 2
                    if (vals[first] == FALSE_BYTE) {
                        conflict = cr
                        while (i < n) ws[j++] = ws[i++]
                    } else {
                        uncheckedEnqueue(first, cr)
                    }
                }
                watchSizes[falseLit] = j
                if (conflict != NO_CONFLICT) {
                    qhead = trail.size
                    return conflict
                }
            }

            val props = propagators[p shr 1]
            if (props != null) {
                for (k in props.indices) {
                    val c = props[k].propagate(this)
                    if (c != null) {
                        extConflict = c
                        qhead = trail.size
                        return EXT_CONFLICT
                    }
                }
            }
        }
        return NO_CONFLICT
    }

    // ------------------------------------------------------------------------------------------
    // Conflict analysis
    // ------------------------------------------------------------------------------------------

    /** Literals of a reason ([NO_REASON] excluded) of variable [v], for [litsFrom] until [litsTo]. */
    private fun reasonLits(r: Int, v: Int): IntArray {
        if (r >= 0) {
            litsFrom = r + HEADER
            litsTo = litsFrom + arena[r + SIZE]
            return arena
        }
        val lits = if (r == EXT_CONFLICT) extConflict else extReasons[v]!!
        litsFrom = 0
        litsTo = lits.size
        return lits
    }

    private var litsFrom = 0
    private var litsTo = 0

    private fun conflictLevel(conflict: Int): Int {
        val lits = reasonLits(conflict, 0)
        var m = 0
        for (k in litsFrom until litsTo) {
            val lv = levels[lits[k] shr 1]
            if (lv > m) m = lv
        }
        return m
    }

    /** Learns from a falsified clause; returns false if the conflict is at level 0. */
    private fun handleConflict(conflict: Int): Boolean {
        counters.conflicts++
        val lvl = conflictLevel(conflict)
        if (lvl == 0) {
            ok = false; return false
        }
        if (lvl < decisionLevel) backtrack(lvl)
        val learnt = analyze(conflict)
        val lbd = computeLbd(learnt)
        if (recentLbds != null) noteConflict(lbd)
        val btLevel = if (learnt.size > 1) levels[varOf(learnt[1])] else 0
        backtrack(btLevel)
        val ex = exchange
        if (ex != null && (learnt.size <= 2 || lbd <= SHARED_LBD)) ex.export(learnt.copyOf(), lbd)
        if (learnt.size == 1) {
            counters.learntClauses++
            uncheckedEnqueue(learnt[0], NO_REASON)
        } else {
            val cr = attach(allocClause(learnt, learnt = true, lbd))
            keepLearnt(cr)
            bumpClause(cr)
            uncheckedEnqueue(learnt[0], cr)
        }
        varInc /= tuning.varDecay
        clauseInc /= 0.999
        return true
    }

    /** Glucose restarts: records the LBD and the trail size of a conflict, and blocks a restart while the trail is long. */
    private fun noteConflict(lbd: Int) {
        val lbds = recentLbds!!
        val trails = recentTrails!!
        lbdConflicts++
        lbdSum += lbd
        trails.push(trail.size)
        if (lbdConflicts > 10000 && lbds.full && trails.full && trail.size > 1.4 * trails.average()) lbds.clear()
        lbds.push(lbd)
    }

    /** Glucose restarts: whether the recent learnt clauses are much worse than the average. */
    private fun glucoseRestart(): Boolean {
        val lbds = recentLbds!!
        if (!lbds.full || lbds.average() * 0.8 <= lbdSum.toDouble() / lbdConflicts) return false
        lbds.clear()
        return true
    }

    private fun analyze(conflict: Int): IntArray {
        val learnt = IntList(16)
        learnt.add(0)
        var pathCount = 0
        var p = -1
        var confl = conflict
        var index = trail.size - 1
        while (true) {
            if (confl >= 0 && isLearnt(confl)) bumpClause(confl)
            val lits = reasonLits(confl, if (p == -1) 0 else varOf(p))
            for (k in litsFrom until litsTo) {
                val q = lits[k]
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
            confl = reasons[varOf(p)]
            check(confl != NO_REASON) { "missing reason during conflict analysis" }
        }
        learnt[0] = negate(p)

        // Remove literals implied by other literals of the clause (local minimisation).
        val toClear = learnt.toIntArray()
        var j = 1
        for (i in 1 until learnt.size) {
            val q = learnt[i]
            if (!redundant(q)) learnt[j++] = q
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

    /** Whether the learnt literal [q] is implied by the other (seen) literals of its reason. */
    private fun redundant(q: Int): Boolean {
        val v = varOf(q)
        val r = reasons[v]
        if (r == NO_REASON) return false
        val lits = reasonLits(r, v)
        for (k in litsFrom until litsTo) {
            val u = varOf(lits[k])
            if (u != v && !seen[u] && levels[u] != 0) return false
        }
        return true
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

    private fun clauseActivity(cr: Int): Float = Float.fromBits(arena[cr + ACTIVITY])

    private fun bumpClause(cr: Int) {
        val a = clauseActivity(cr) + clauseInc.toFloat()
        arena[cr + ACTIVITY] = a.toRawBits()
        if (a > tuning.clauseActivityLimit) {
            val scale = 1 / tuning.clauseActivityLimit
            for (i in 0 until learnts.size) {
                val c = learnts[i]
                arena[c + ACTIVITY] = (clauseActivity(c) * scale).toFloat().toRawBits()
            }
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
        val lbd = if (ordered.size > 1) computeLbd(ordered) else 0

        if (nonFalse == 0) {
            if (ordered.size == 1) {
                // A unit nogood that is violated: backtrack to the root and assert it.
                backtrack(0)
                if (value(ordered[0]) == FALSE) {
                    ok = false; return false
                }
                uncheckedEnqueue(ordered[0], NO_REASON)
                return true
            }
            val cr = attach(allocClause(ordered, learnt = true, lbd))
            keepLearnt(cr)
            return handleConflict(cr)
        }
        if (nonFalse == 1) {
            val l = ordered[0]
            val trueAbove = value(l) == TRUE && levels[varOf(l)] > maxFalseLevel
            if (value(l) == UNDEF || trueAbove) {
                if (maxFalseLevel < decisionLevel) backtrack(maxFalseLevel)
                if (ordered.size == 1) {
                    if (decisionLevel > 0) backtrack(0)
                    uncheckedEnqueue(l, NO_REASON)
                    return true
                }
                val cr = attach(allocClause(ordered, learnt = true, lbd))
                keepLearnt(cr)
                uncheckedEnqueue(l, cr)
                return true
            }
        }
        if (ordered.size == 1) {
            // Satisfied unit clause (true literal): make it a root-level fact when possible.
            if (levels[varOf(ordered[0])] == 0) return true
            backtrack(0)
            uncheckedEnqueue(ordered[0], NO_REASON)
            return true
        }
        keepLearnt(attach(allocClause(ordered, learnt = true, lbd)))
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
            uncheckedEnqueue(lits[0], NO_REASON)
            return true
        }
        backtrack(levels[varOf(lits[0])] - 1)
        val cr = attach(allocClause(lits, learnt = false))
        clauseCount++
        uncheckedEnqueue(lits[0], cr)
        return true
    }

    /** Backtracks to decision level 0, for example to add clauses after a model was found. */
    fun backtrackToRoot() = backtrack(0)

    // ------------------------------------------------------------------------------------------
    // Search
    // ------------------------------------------------------------------------------------------

    private fun keepLearnt(cr: Int) {
        learnts.add(cr)
        counters.learntClauses++
    }

    private enum class Status { SAT, UNSAT, FAILED_ASSUMPTIONS, RESTART, CANCELLED }

    /**
     * Adds the clauses waiting in the [exchange] as learnt clauses; only at decision level 0.
     * Clauses over variables this solver does not have are dropped.
     */
    private fun importClauses() {
        val ex = exchange ?: return
        while (ok) {
            val input = ex.poll() ?: return
            val pruned = IntList(input.size)
            var satisfied = false
            for (l in input) {
                if (varOf(l) > numVars) {
                    satisfied = true; break
                }
                when (value(l)) {
                    TRUE -> {
                        satisfied = true; break
                    }
                    UNDEF -> pruned.add(l)
                }
            }
            if (satisfied) continue
            imported++
            when (pruned.size) {
                0 -> ok = false
                1 -> {
                    uncheckedEnqueue(pruned[0], NO_REASON)
                    if (propagate() != NO_CONFLICT) ok = false
                }
                else -> keepLearnt(attach(allocClause(pruned.toIntArray(), learnt = true, lbd = pruned.size)))
            }
        }
    }

    private fun newDecisionLevel() = trailLim.add(trail.size)

    private fun backtrack(level: Int) {
        if (decisionLevel <= level) return
        val stop = trailLim[level]
        for (i in trail.size - 1 downTo stop) {
            val lit = trail[i]
            val v = lit shr 1
            preferNegative[v] = isNegative(lit)
            vals[lit] = 0
            vals[lit xor 1] = 0
            reasons[v] = NO_REASON
            extReasons[v] = null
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
        cancelled = false
        if (!ok) return false
        if (assumptions.isNotEmpty() || this.assumptions.isNotEmpty()) backtrack(0)
        this.assumptions = assumptions
        while (true) {
            if (exchange != null && decisionLevel == 0) {
                importClauses()
                if (!ok) return false
            }
            val budget = if (glucose) Int.MAX_VALUE else (luby(restarts) * tuning.restartBase).toInt()
            when (search(budget)) {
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
                Status.CANCELLED -> {
                    backtrack(0)
                    cancelled = true
                    return false
                }
            }
        }
    }

    private fun search(maxConflicts: Int): Status {
        var local = 0
        val cancel = cancellation
        while (true) {
            val conflict = propagate()
            if (conflict != NO_CONFLICT) {
                local++
                if (!handleConflict(conflict)) return Status.UNSAT
                if (cancel != null && cancel.requested) return Status.CANCELLED
                continue
            }
            val total = trail.size == numVars
            val th = theory
            if (th != null && (total || !assumeFirst || decisionLevel >= assumptions.size)) {
                val before = trail.size
                val extra = th.check(this, total)
                // A cancelled check may have given up, so its verdict does not count.
                if (cancel != null && cancel.requested) return Status.CANCELLED
                if (extra.isNotEmpty()) {
                    for (c in extra) if (!addTheoryClause(c)) return Status.UNSAT
                    continue
                }
                if (trail.size != before) continue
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
                // Before the model too: a requested cancellation wins even if propagation alone
                // assigned every variable, as it does with a theory (checked above).
                if (cancel != null && cancel.requested) return Status.CANCELLED
                if (total) return Status.SAT
                if (local >= maxConflicts || (glucose && glucoseRestart())) return Status.RESTART
                if (learnts.size - trail.size >= maxLearnts) reduceLearnts()
                val v = pickBranchVar()
                counters.decisions++
                next = if (preferNegative[v]) negLit(v) else posLit(v)
            }
            newDecisionLevel()
            uncheckedEnqueue(next, NO_REASON)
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
            if (r == NO_REASON) {
                out.add(trail[i])
            } else {
                val lits = reasonLits(r, x)
                for (k in litsFrom until litsTo) {
                    val u = varOf(lits[k])
                    if (u != x && levels[u] > 0) seen[u] = true
                }
            }
            seen[x] = false
        }
        seen[varOf(p)] = false
        return out.toIntArray()
    }

    private fun pickBranchVar(): Int {
        if (tuning.randomDecisions > 0.0 && random!!.nextDouble() < tuning.randomDecisions) {
            // The variable stays in the heap; it is skipped there once it is assigned.
            val v = 1 + random.nextInt(numVars)
            if (vals[posLit(v)].toInt() == UNDEF) return v
        }
        while (heap.size > 0) {
            val v = heap.removeMax()
            if (vals[posLit(v)].toInt() == UNDEF) return v
        }
        error("no unassigned variable although assignment is partial")
    }

    // ------------------------------------------------------------------------------------------
    // Learnt clause deletion
    // ------------------------------------------------------------------------------------------

    /** Whether the clause is the reason of an assigned literal (which is one of its first two). */
    private fun locked(cr: Int): Boolean {
        val a = arena[cr + HEADER]
        if (reasons[varOf(a)] == cr && vals[a] == TRUE_BYTE) return true
        val b = arena[cr + HEADER + 1]
        return reasons[varOf(b)] == cr && vals[b] == TRUE_BYTE
    }

    /**
     * Deletes up to half of the learnt clauses: the ones with the highest LBD, and among those
     * the least active ones, except binary, glue ([SatTuning.glueLbd]) and locked clauses.
     */
    private fun reduceLearnts() {
        reductions++
        val n = learnts.size
        // Sort keys, worst first: 63 - LBD (capped at 63) in bits 57..62, the activity (non-negative
        // float bits, which sort like the floats, less the lowest 8 bits) in bits 34..56, and the
        // index in the list, which keeps ties in list order, in bits 0..33.
        val keys = LongArray(n) { i ->
            val cr = learnts[i]
            ((63 - minOf(lbdOf(cr), 63)).toLong() shl 57) or ((arena[cr + ACTIVITY] ushr 8).toLong() shl 34) or i.toLong()
        }
        keys.sort()
        val limit = n / 2
        var removed = 0
        for (key in keys) {
            if (removed >= limit) break
            val cr = learnts[(key and 0x3ffffffffL).toInt()]
            if (arena[cr + SIZE] > 2 && lbdOf(cr) > tuning.glueLbd && !locked(cr)) {
                arena[cr + FLAGS] = arena[cr + FLAGS] or REMOVED
                wasted += HEADER + arena[cr + SIZE]
                removed++
            }
        }
        if (removed > 0) {
            var j = 0
            for (i in 0 until n) {
                val cr = learnts[i]
                if (arena[cr + FLAGS] and REMOVED == 0) learnts[j++] = cr
            }
            learnts.shrinkTo(j)
            dropRemovedWatches()
            if (wasted > arenaTop / 5) compactArena()
        }
        // Arithmetic growth, as in Glucose: the database stays small on long runs (a geometric
        // growth let it reach hundreds of thousands of clauses on hamilton 20 x 20).
        maxLearnts += tuning.initialMaxLearnts * 0.075
    }

    /** Drops the watches of removed clauses (which are never binary). */
    private fun dropRemovedWatches() {
        for (lit in 2 until 2 * (numVars + 1)) {
            val n = watchSizes[lit]
            if (n == 0) continue
            val ws = watches[lit]!!
            var j = 0
            for (i in 0 until n step 2) {
                val cr = ws[i]
                if (arena[cr + FLAGS] and REMOVED == 0) {
                    ws[j] = cr; ws[j + 1] = ws[i + 1]; j += 2
                }
            }
            watchSizes[lit] = j
        }
    }

    /**
     * Copies the clauses that are not removed into a new arena and relocates every reference to
     * them: watches, reasons and learnt clauses. The old header of a moved clause holds its new
     * offset in the activity slot.
     */
    private fun compactArena() {
        compactions++
        val old = arena
        val live = arenaTop - wasted
        val fresh = IntArray(maxOf(256, live + (live shr 1)))
        var top = 0
        var cr = 0
        while (cr < arenaTop) {
            val len = HEADER + old[cr + SIZE]
            if (old[cr + FLAGS] and REMOVED == 0) {
                System.arraycopy(old, cr, fresh, top, len)
                old[cr + ACTIVITY] = top
                top += len
            }
            cr += len
        }
        for (lit in 2 until 2 * (numVars + 1)) {
            val ws = watches[lit]
            if (ws != null) for (i in 0 until watchSizes[lit] step 2) ws[i] = old[ws[i] + ACTIVITY]
            val bw = binWatches[lit]
            if (bw != null) for (i in 1 until binSizes[lit] step 2) bw[i] = old[bw[i] + ACTIVITY]
        }
        for (i in 0 until trail.size) {
            val v = varOf(trail[i])
            val r = reasons[v]
            if (r >= 0) reasons[v] = old[r + ACTIVITY]
        }
        for (i in 0 until learnts.size) learnts[i] = old[learnts[i] + ACTIVITY]
        arena = fresh
        arenaTop = top
        wasted = 0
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

/** The last [capacity] ints pushed, with their sum. */
private class BoundedQueue(private val capacity: Int) {
    private val items = IntArray(capacity)
    private var next = 0
    private var size = 0
    private var sum = 0L

    val full: Boolean get() = size == capacity

    fun push(x: Int) {
        if (size == capacity) sum -= items[next] else size++
        items[next] = x
        sum += x
        next = if (next + 1 == capacity) 0 else next + 1
    }

    fun average(): Double = sum.toDouble() / size

    fun clear() {
        next = 0; size = 0; sum = 0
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

    override fun propagate(solver: SatSolver): IntArray? {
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
