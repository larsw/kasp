package io.kasp.solve

import io.kasp.Optimization
import io.kasp.OptimizationStrategy
import io.kasp.ground.GroundProgram
import io.kasp.ground.HeadKind
import java.lang.ref.Cleaner
import java.lang.ref.Reference
import java.util.concurrent.ArrayBlockingQueue
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicReference

/**
 * A lazy sequence of models that can be closed. Closing matters only for a parallel run that is
 * abandoned before its end: it stops the run's threads. A sequential run has nothing to close.
 */
internal abstract class ModelSequence : Sequence<Model>, AutoCloseable {
    companion object {
        fun of(models: Sequence<Model>): ModelSequence = object : ModelSequence() {
            override fun iterator(): Iterator<Model> = models.iterator()
            override fun close() = Unit
        }
    }
}

/** The best answer set the engines of an optimisation portfolio have found so far. */
internal class SharedBound {
    private val best = AtomicReference<Model?>(null)

    val model: Model? get() = best.get()

    /** Makes [candidate] the best answer set if its cost is lexicographically below the best one's. */
    fun offer(candidate: Model) {
        while (true) {
            val current = best.get()
            if (current != null && compareCosts(candidate.rawCost, current.rawCost) >= 0) return
            if (best.compareAndSet(current, candidate)) return
        }
    }

    private fun compareCosts(a: LongArray, b: LongArray): Int {
        for (i in a.indices) if (a[i] != b[i]) return a[i].compareTo(b[i])
        return 0
    }
}

/** Models waiting for the consumer of a parallel enumeration; the enumeration is lazy up to this many. */
private const val HAND_OFF_CAPACITY = 256

/** A parallel enumeration splits the search space into at least this many cubes per thread (if it can). */
private const val CUBES_PER_THREAD = 8

/** The number of cubes aimed at is at most this, however many threads. */
private const val MAX_CUBES = 4096

/** How long a blocked thread waits before it looks at its cancellation again. */
private const val POLL_MILLIS = 20L

/** How long the end of a run waits for each of its threads; they poll their cancellation and end on their own. */
private const val JOIN_MILLIS = 10_000L

private val CLEANER: Cleaner by lazy { Cleaner.create() }
private val RUN_IDS = AtomicInteger()

/**
 * The engines of a portfolio: number 0 runs on [base], so that the portfolio contains the
 * sequential search; the others differ in seed, restart policy, initial phase and random decisions.
 */
internal fun portfolio(base: SatTuning, size: Int): List<SatTuning> = List(size) { i ->
    if (i == 0) {
        base
    } else {
        val other = if (base.restartPolicy == RestartPolicy.LUBY) RestartPolicy.GLUCOSE else RestartPolicy.LUBY
        base.copy(
            seed = i.toLong(),
            restartPolicy = if (i % 2 == 1) other else base.restartPolicy,
            initialPhase = if (i % 4 == 2) InitialPhase.RANDOM else base.initialPhase,
            randomDecisions = if (i % 4 == 3) 0.02 else base.randomDecisions,
        )
    }
}

private fun describe(index: Int, tuning: SatTuning, kind: String? = null): String = buildString {
    append("engine ").append(index).append(" (")
    if (kind != null) append(kind).append(", ")
    append(tuning.restartPolicy.name.lowercase()).append(" restarts")
    if (tuning.seed != 0L) append(", seed ").append(tuning.seed)
    if (tuning.initialPhase == InitialPhase.RANDOM) append(", random phases")
    if (tuning.randomDecisions > 0.0) append(", ").append(tuning.randomDecisions).append(" random decisions")
    append(")")
}

/**
 * Answer sets with several threads ([threads] > 1):
 *  - one answer set without optimisation: a portfolio of engines, the first to finish wins;
 *  - the optimum: a portfolio in which core-guided engines race branch-and-bound engines, all
 *    sharing the best answer set found as their bound;
 *  - more than one answer set (all, or all optimal ones once the optimum is known): the search
 *    space is split into disjoint cubes, and every thread enumerates one cube after the other.
 *
 * The same answer sets come out as with one thread, but in an order that changes from run to run.
 *
 * Threads: every iteration of the sequence is a run with its own daemon threads, started when the
 * first answer set is asked for. They end when the run is over (the sequence is exhausted, or
 * `models` answer sets were produced), when the sequence is [closed][ModelSequence.close], or when
 * an abandoned iterator is garbage collected; until then, the threads of an abandoned enumeration
 * wait with at most [HAND_OFF_CAPACITY] answer sets nobody took.
 */
internal fun parallelAnswerSets(
    gp: GroundProgram,
    models: Int,
    optimization: Optimization,
    strategy: OptimizationStrategy,
    tuning: SatTuning,
    counters: SolverCounters,
    threads: Int,
): ModelSequence = ParallelModels(gp, models, optimization, strategy, tuning, counters, threads)

private class ParallelModels(
    private val gp: GroundProgram,
    private val models: Int,
    private val optimization: Optimization,
    private val strategy: OptimizationStrategy,
    private val tuning: SatTuning,
    private val counters: SolverCounters,
    private val threads: Int,
) : ModelSequence() {
    private val runs = ArrayList<Run>()
    private var closed = false

    override fun iterator(): Iterator<Model> {
        val run = Run(counters, threads)
        synchronized(runs) {
            if (closed) run.cancellation.request() else runs += run
        }
        val source = sequence {
            try {
                solve(run)
            } finally {
                run.end()
                synchronized(runs) { runs -= run }
            }
        }.iterator()
        // The threads of the run must not keep the iterator alive, or it would never be collected:
        // they know the run (its cancellation and queues) only, and so does the cleaning action.
        val iterator = RunIterator(source)
        val cancellation = run.cancellation
        CLEANER.register(iterator) { cancellation.request() }
        return iterator
    }

    override fun close() {
        val open = synchronized(runs) {
            closed = true
            ArrayList(runs).also { runs.clear() }
        }
        open.forEach { it.end() }
    }

    private suspend fun SequenceScope<Model>.solve(run: Run) {
        counters.threads = threads
        if (run.cancellation.requested) return
        val optimize = gp.weak.isNotEmpty() && optimization == Optimization.OPTIMAL
        val useCosts = gp.weak.isNotEmpty()
        if (!optimize) {
            if (models == 1) run.first(gp, useCosts, tuning)?.let { yield(it) } else enumerate(run, null, useCosts)
            return
        }
        val best = run.optimum(gp, strategy, tuning) ?: return
        // The optimum is known; the other optimal answer sets are all those that cost no more.
        if (models == 1) yield(best) else enumerate(run, best.rawCost, useCosts = true)
    }

    private suspend fun SequenceScope<Model>.enumerate(run: Run, bound: LongArray?, useCosts: Boolean) {
        val enumeration = run.enumeration(gp, bound, useCosts, tuning)
        var count = 0
        try {
            while (true) {
                val model = enumeration.next() ?: break
                yield(model)
                count++
                if (models in 1..count) break
            }
        } finally {
            enumeration.end()
        }
    }
}

private class RunIterator(private val source: Iterator<Model>) : Iterator<Model> {
    // The fences keep this iterator reachable during the calls, or the cleaner could cancel a run
    // whose iterator was last used for exactly that call (as in `sequence.any()`).
    override fun hasNext(): Boolean = try {
        source.hasNext()
    } finally {
        Reference.reachabilityFence(this)
    }

    override fun next(): Model = try {
        source.next()
    } finally {
        Reference.reachabilityFence(this)
    }
}

/** One iteration of a parallel sequence: its threads, their cancellation and their statistics. */
private class Run(private val counters: SolverCounters, val threads: Int) {
    val cancellation = Cancellation()
    private val id = RUN_IDS.incrementAndGet()
    private val started = ArrayList<Thread>()
    private val failure = AtomicReference<Throwable?>(null)

    /** Starts a daemon thread that runs [body]; whatever it throws ends the run and is thrown by [check]. */
    fun start(name: String, body: () -> Unit): Thread {
        val thread = Thread({
            try {
                body()
            } catch (t: Throwable) {
                failure.compareAndSet(null, t)
                cancellation.request()
            }
        }, "kasp-$id-$name")
        thread.isDaemon = true
        synchronized(started) { started += thread }
        thread.start()
        return thread
    }

    /**
     * Waits until the race of [threads] is over: one of them finishes and cancels the others, or
     * the run is cancelled. However long that takes; the result of a race must not depend on a timeout.
     */
    fun await(threads: List<Thread>) {
        for (t in threads) t.join()
        synchronized(started) { started.removeAll { !it.isAlive } }
    }

    /** Waits (not forever) for [threads] to end, which they do soon after their cancellation is requested. */
    fun join(threads: List<Thread>) {
        for (t in threads) {
            if (t === Thread.currentThread()) continue
            t.join(JOIN_MILLIS)
        }
        synchronized(started) { started.removeAll { !it.isAlive } }
    }

    fun check() {
        failure.get()?.let { throw IllegalStateException("a solver thread failed: $it", it) }
    }

    /** A race ends without a winner only when the run is cancelled; anything else must not pass for "no answer set". */
    private fun undecided(): Model? {
        check(cancellation.requested) { "the portfolio ended without a result" }
        return null
    }

    /** Stops every thread of the run. */
    fun end() {
        cancellation.request()
        join(synchronized(started) { ArrayList(started) })
    }

    inline fun <T> timed(block: () -> T): T {
        val start = System.nanoTime()
        try {
            return block()
        } finally {
            counters.solveNanos += System.nanoTime() - start
        }
    }

    /** The engines of a run are about equally large, so any of them may report its size. */
    private fun sized(engine: Engine) {
        counters.satVariables = engine.sat.variableCount.toLong()
        counters.satClauses = engine.sat.clauseCount.toLong()
    }

    // ------------------------------------------------------------------------------------------
    // Portfolio: one answer set
    // ------------------------------------------------------------------------------------------

    private class Won(val index: Int, val model: Model?)

    /**
     * The first answer set any engine of the portfolio finds; null if there is none (the first
     * engine to finish proved it) or the run was cancelled.
     *
     * The engines exchange their short learnt clauses. That is sound here because the translation
     * of the ground program is deterministic, so all engines have the same variables and clauses,
     * and because without a cost bound and without blocked models every clause an engine adds
     * (learnt clauses, loop nogoods, reasons of weight constraints) holds in every answer set.
     */
    fun first(gp: GroundProgram, useCosts: Boolean, base: SatTuning): Model? = timed {
        val tunings = portfolio(base, threads)
        val race = Cancellation(cancellation)
        val winner = AtomicReference<Won?>(null)
        val exchange = Exchange(threads)
        val workers = List(threads) { counters.worker() }
        val running = List(threads) { i ->
            start("portfolio-$i") {
                val engine = Engine(gp, null, strict = false, useCosts, tunings[i], workers[i], race)
                sized(engine)
                engine.sat.exchange = exchange.port(i)
                val found = engine.sat.solve()
                if (!engine.sat.cancelled && winner.compareAndSet(null, Won(i, if (found) engine.model() else null))) race.request()
            }
        }
        await(running)
        check()
        val won = winner.get() ?: return@timed undecided()
        counters.winner = describe(won.index, tunings[won.index])
        won.model
    }

    /** A lock-free queue of clauses per engine; an exported clause goes to all other engines. */
    private class Exchange(size: Int) {
        private val inboxes = List(size) { ConcurrentLinkedQueue<IntArray>() }

        fun port(index: Int): ClauseExchange = object : ClauseExchange {
            override fun export(lits: IntArray, lbd: Int) {
                for (i in inboxes.indices) if (i != index) inboxes[i].add(lits)
            }

            override fun poll(): IntArray? = inboxes[index].poll()
        }
    }

    // ------------------------------------------------------------------------------------------
    // Portfolio: the optimum
    // ------------------------------------------------------------------------------------------

    /**
     * An optimal answer set, or null if there is no answer set or the run was cancelled. Engines
     * with an even number use [strategy], the others the other strategy. All offer their answer
     * sets to one [SharedBound]: it is the bound of the branch-and-bound engines and the upper
     * bound of the core-guided ones. When the first engine finishes (branch and bound: nothing is
     * cheaper than the bound; core-guided: the lower bound is met), the shared answer set is optimal.
     *
     * No clauses are exchanged: here they depend on the bound an engine had when it learnt them,
     * and core-guided engines add variables of their own.
     */
    fun optimum(gp: GroundProgram, strategy: OptimizationStrategy, base: SatTuning): Model? = timed {
        val tunings = portfolio(base, threads)
        val race = Cancellation(cancellation)
        val shared = SharedBound()
        val winner = AtomicInteger(-1)
        val workers = List(threads) { counters.worker() }
        fun coreGuided(i: Int) = (i % 2 == 0) == (strategy == OptimizationStrategy.CORE_GUIDED)
        val running = List(threads) { i ->
            start("optimum-$i") {
                val sat: SatSolver
                if (coreGuided(i)) {
                    val engine = Engine(gp, null, strict = false, useCosts = true, tunings[i], workers[i], race)
                    sat = engine.sat
                    CoreGuided(engine, shared).optimize()
                    sized(engine)
                } else {
                    val engine = Engine(gp, null, strict = true, useCosts = true, tunings[i], workers[i], race, shared)
                    sat = engine.sat
                    sized(engine)
                    while (sat.solve()) shared.offer(engine.model())
                }
                if (!sat.cancelled && winner.compareAndSet(-1, i)) race.request()
            }
        }
        await(running)
        check()
        val won = winner.get()
        if (won < 0) return@timed undecided()
        counters.winner = describe(won, tunings[won], if (coreGuided(won)) "core-guided" else "branch and bound")
        shared.model
    }

    // ------------------------------------------------------------------------------------------
    // Enumeration by cubes
    // ------------------------------------------------------------------------------------------

    /** Starts the threads that enumerate the answer sets (those within [bound], if given). */
    fun enumeration(gp: GroundProgram, bound: LongArray?, useCosts: Boolean, tuning: SatTuning): Enumeration {
        val cubes = cubes(gp, minOf(MAX_CUBES, threads * CUBES_PER_THREAD))
        val enumeration = Enumeration(this, minOf(threads, cubes.size))
        val nextCube = AtomicInteger()
        val stop = enumeration.stop
        val queue = enumeration.queue
        fun put(item: Any): Boolean {
            while (!queue.offer(item, POLL_MILLIS, TimeUnit.MILLISECONDS)) if (stop.requested) return false
            return true
        }
        val workers = List(enumeration.size) { counters.worker() }
        enumeration.running = List(enumeration.size) { i ->
            start("enumerate-$i") {
                val engine = Engine(gp, bound, strict = false, useCosts, tuning, workers[i], stop)
                sized(engine)
                val sat = engine.sat
                cubes@ while (!stop.requested) {
                    val c = nextCube.getAndIncrement()
                    if (c >= cubes.size) break
                    val cube = cubes[c]
                    val assumptions = IntArray(cube.size) { k -> engine.atomLiteral(cube[k] ushr 1).let { if (cube[k] and 1 == 1) negate(it) else it } }
                    // A blocking clause contains the negated assumptions, so it excludes one answer
                    // set of this cube only and stays valid for the cubes this engine takes later.
                    var found = sat.solve(assumptions)
                    while (found) {
                        if (!put(engine.model())) break@cubes
                        found = sat.blockDecisions() && sat.solve(assumptions)
                    }
                }
                put(Enumeration.DONE)
            }
        }
        return enumeration
    }
}

/** The consumer's side of a parallel enumeration. */
private class Enumeration(private val run: Run, val size: Int) {
    val stop = Cancellation(run.cancellation)
    val queue = ArrayBlockingQueue<Any>(HAND_OFF_CAPACITY)
    var running: List<Thread> = emptyList()
    private var live = size

    /** The next answer set, in no particular order; null when there are no more or the run was cancelled. */
    fun next(): Model? = run.timed {
        while (live > 0) {
            val item = queue.poll(POLL_MILLIS, TimeUnit.MILLISECONDS)
            when {
                item == null -> if (stop.requested) return@timed null
                item === DONE -> live--
                else -> return@timed item as Model
            }
        }
        null
    }

    fun end() {
        stop.request()
        run.join(running)
        queue.clear()
        run.check()
    }

    companion object {
        val DONE = Any()
    }
}

/**
 * Splits the answer sets into disjoint cubes that cover all of them: at least [target] if the
 * program allows. A cube is a list of atoms that are assumed true (atom id * 2) or false
 * (atom id * 2 + 1).
 *
 * The cubes are the combinations of one alternative per group of atoms. For a group `a1, ..., an`
 * the alternatives are `a1`, `not a1 and a2`, ..., `not a1 and ... and not an`: exactly one of
 * them holds in any answer set, so the cubes are disjoint and cover everything, whatever the
 * groups are. The choice of groups only decides how evenly the work is spread. Atoms that are
 * counted together by an aggregate, or that share a disjunctive head, make a group (often exactly
 * one of them is true, and then all alternatives but the last are about equally large); if those
 * do not suffice, each chosen atom is a group of its own, the most constrained atoms first.
 */
internal fun cubes(gp: GroundProgram, target: Int): List<IntArray> {
    val free = BooleanArray(gp.size) { !gp.certain[it] }
    val groups = ArrayList<IntArray>()
    var product = 1L
    fun take(group: List<Int>) {
        if (product >= target) return
        val atoms = group.filter { free[it] }.distinct()
        // Take a group only if it is whole, so that groups do not overlap.
        if (atoms.size < 2 || atoms.size != group.distinct().size || atoms.size > 64) return
        atoms.forEach { free[it] = false }
        groups += atoms.toIntArray()
        product *= atoms.size + 1
    }
    for (rule in gp.rules) {
        if (rule.kind == HeadKind.DISJUNCTIVE && rule.head.size > 1) take(rule.head)
        for (agg in rule.body.aggs) take(agg.aggregate.elements.flatMap { it.pos })
    }
    if (product < target) {
        val chosen = BooleanArray(gp.size)
        val occurrences = IntArray(gp.size)
        for (rule in gp.rules) {
            if (rule.kind == HeadKind.CHOICE) rule.head.forEach { chosen[it] = true }
            rule.body.pos.forEach { occurrences[it]++ }
            rule.body.neg.forEach { occurrences[it]++; chosen[it] = true }
        }
        val candidates = (0 until gp.size).filter { free[it] && chosen[it] }.sortedByDescending { occurrences[it] }
        for (a in candidates) {
            if (product >= target) break
            groups += intArrayOf(a)
            product *= 2
        }
    }
    var result = listOf(IntArray(0))
    for (group in groups) {
        val alternatives = List(group.size + 1) { j ->
            IntArray(minOf(j + 1, group.size)) { k -> if (k < j) group[k] * 2 + 1 else group[k] * 2 }
        }
        result = result.flatMap { prefix -> alternatives.map { prefix + it } }
    }
    return result
}
