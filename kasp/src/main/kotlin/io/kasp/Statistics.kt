package io.kasp

import arrow.core.Option
import arrow.core.none
import arrow.core.some
import arrow.core.toOption
import io.kasp.solve.SolverCounters
import kotlin.time.Duration
import kotlin.time.Duration.Companion.nanoseconds

/**
 * Statistics of one solving run, as a snapshot. Counters are cumulative over everything the run
 * did so far, so a snapshot taken while a lazy answer set sequence is partly consumed only covers
 * the work done up to that point.
 */
public data class SolveStatistics(
    /** Time spent grounding (rewriting and instantiating the program; parsing excluded). */
    val groundingTime: Duration,
    /** Time spent solving: translation to SAT plus every search call made so far. Time between pulls on the sequence is not counted. */
    val solvingTime: Duration,
    /** Atoms of the ground program. */
    val groundAtoms: Long,
    /** Rules of the ground program (facts are atoms, not rules). */
    val groundRules: Long,
    /** Variables of the SAT problem (of the most recent search engine when optimizing). */
    val satVariables: Long,
    /** Original clauses of the SAT problem, excluding learnt ones (of the most recent search engine when optimizing). */
    val satClauses: Long,
    val conflicts: Long,
    val decisions: Long,
    val restarts: Long,
    /** Clauses learnt from conflicts and added by the unfounded-set checks. */
    val learntClauses: Long,
    /**
     * Unfounded-set checks: one per component and check that had atoms to look at (atoms that lost
     * their supporting rule), including minimality checks.
     */
    val unfoundedSetChecks: Long,
    /**
     * Unfounded sets found, each with its loop nogood: added as a clause when one of the set's
     * atoms is true, otherwise the reason that makes its atoms false. Minimality checks count one
     * clause each.
     */
    val loopNogoods: Long,
    /**
     * Solver threads ([SolveOptions.threads]). With more than one, the counters are sums over all
     * engines, [solvingTime] is the time the consumer waited for the threads, and a snapshot taken
     * while threads are running may lag behind them.
     */
    val threads: Int = 1,
    /** With a portfolio: the engine that finished first and so produced the result. */
    val portfolioWinner: Option<String> = none(),
) {
    /** One `name: value` line per statistic, for humans. */
    override fun toString(): String = listOf(
        "grounding time" to groundingTime,
        "solving time" to solvingTime,
        "ground atoms" to groundAtoms,
        "ground rules" to groundRules,
        "sat variables" to satVariables,
        "sat clauses" to satClauses,
        "conflicts" to conflicts,
        "decisions" to decisions,
        "restarts" to restarts,
        "learnt clauses" to learntClauses,
        "unfounded-set checks" to unfoundedSetChecks,
        "loop nogoods" to loopNogoods,
    ).plus(if (threads > 1) listOf("threads" to threads) else emptyList())
        .plus(portfolioWinner.fold({ emptyList() }) { listOf("portfolio winner" to it) })
        .joinToString("\n") { (name, value) -> "$name: $value" }
}

/**
 * Observes a solving run: pass it in [SolveOptions.monitor], then read [statistics] at any time,
 * also while the answer set sequence is being consumed. One monitor observes one run.
 */
public class SolveMonitor {
    private var counters: SolverCounters? = null

    internal fun attach(counters: SolverCounters) {
        this.counters = counters
    }

    /** The statistics so far; absent until a solve call with this monitor has started. */
    public fun statistics(): Option<SolveStatistics> = counters?.let { c ->
        SolveStatistics(
            groundingTime = c.groundNanos.nanoseconds,
            solvingTime = c.solveNanos.nanoseconds,
            groundAtoms = c.groundAtoms,
            groundRules = c.groundRules,
            satVariables = c.satVariables,
            satClauses = c.satClauses,
            conflicts = c.total { it.conflicts },
            decisions = c.total { it.decisions },
            restarts = c.total { it.restarts },
            learntClauses = c.total { it.learntClauses },
            unfoundedSetChecks = c.total { it.unfoundedChecks },
            loopNogoods = c.total { it.loopNogoods },
            threads = c.threads,
            portfolioWinner = c.winner.toOption(),
        ).some()
    } ?: none()
}
