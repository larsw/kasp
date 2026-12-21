package io.kasp

import arrow.core.Either
import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.solve.SatTuning
import io.kasp.syntax.parseProgram
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import kotlin.random.Random

/**
 * A session must give the answer sets, optima and costs of its whole program solved from scratch, with
 * the assumptions as constraints: random programs, added in random pieces, with solves in between
 * whose answer sets are read at once, in turns with later calls, or only in part. Most of a later layer of
 * rules defines predicates of its own, so that additions of every kind occur: those that a kept solver
 * goes on with, and those that need a new one.
 */
@OptIn(ExperimentalKotest::class)
internal class SessionDifferentialSpec : FunSpec({

    /** At most this many answer sets are compared; calls with more are left out. */
    val limit = 150

    fun cost(a: AnswerSet) = a.cost.filter { it.value != 0L }.joinToString(" ", " cost ") { "${it.value}@${it.level}" }

    /** The answer sets of [text] in which [assumed] hold, solved from scratch; or the error. */
    fun scratch(text: String, assumed: List<String>, options: SolveOptions): Either<KaspError, List<String>> = either {
        val constraints = assumed.map { if (it.startsWith("not ")) ":- ${it.removePrefix("not ")}." else ":- not $it." }
        val program = parseProgram(text + constraints.joinToString("\n", "\n"))
        solvePipeline(program, emptyList(), options.copy(models = limit, threads = 1), ObjectContext.EMPTY).map { "$it${cost(it)}" }.toList()
    }

    /** A call whose answer sets are not all read yet. */
    class Reading(val clue: String, val answers: AnswerSets, val expected: List<String>, val shares: Boolean) {
        val iterator = answers.iterator()
        val found = ArrayList<String>()
        var search = 0

        /** Whether the solver held the answer set of this call when it moved on to a larger program. */
        var handedOver = false

        /** Reads up to [n] more; when there are none left, the call must have given each expected answer set once. */
        fun read(n: Int): Boolean {
            repeat(n) {
                if (!iterator.hasNext()) {
                    withClue(clue) { found.sorted() shouldBe expected.sorted() }
                    return true
                }
                found += iterator.next().let { "$it${cost(it)}" }
            }
            return false
        }
    }

    val counts = HashMap<String, Int>()
    fun count(what: String, n: Int = 1) = counts.merge(what, n, Int::plus)

    fun run(seed: Long) {
        val r = Random(seed)
        val tuning = listOf(SatTuning.DEFAULT, NO_GLUE, NO_GLUE_GLUCOSE).random(r)
        val parallelism = if (r.nextBoolean()) GroundParallelism() else GroundParallelism(3, minWork = 0, partWork = 2, adaptive = false)
        val extra = listOf("e(1,${r.nextInt(1, 10)}).", "n(9).", "p1(1,2).", "p2(2).", "x(X) :- p0(X), not p3(X).", "{ x(X) } :- n(X), X < 3.", ":- x(1), not x(2).")
        // Constraints that a later definition of y changes, and nothing else does.
        val late = listOf("{ y(X) } :- n(X), X < 3.", ":- not y(1).", ":- not y(2), y(1).", ":- #count{ X : y(X) } < 2.", ":- #count{ X : y(X) } > 1.", ":- y(X), not y(X+1).")
        val layered = layeredProgram(r) + extra.shuffled(r).take(r.nextInt(4)) + if (r.nextInt(3) == 0) late.shuffled(r).take(r.nextInt(2, 4)) else emptyList()
        val statements = if (r.nextInt(4) == 0) layered.shuffled(r) else layered
        var text = ""
        val session = kasp { AspSession.open(AspModule(), SolveOptions(), tuning, parallelism) }
        val open = ArrayList<Reading>()
        var searches = 0
        var pending = statements
        while (pending.isNotEmpty()) {
            val increment = pending.take(r.nextInt(1, 5)).joinToString("\n")
            pending = pending.drop(increment.lines().size)
            val next = "$text\n$increment"
            val expected = scratch(next, emptyList(), SolveOptions(optimization = Optimization.IGNORE))
            val hadEngine = session.hasEngine
            val extensions = session.extensions
            val added = either { session.add(increment) }
            withClue("seed $seed\n$next") { added.isLeft() shouldBe expected.isLeft() }
            if (added.isRight()) text = next else count("errors")
            if (added.isRight() && hadEngine) count(if (session.hasEngine) "kept engine" else "new engine")
            if (added.isRight() && hadEngine && session.hasEngine) open.filter { it.shares && it.found.size == 1 && it.search == searches }.forEach { it.handedOver = true }
            if (added.isRight()) count(if (session.extensions > extensions) "extended grounder" else "new grounder")
            // Atoms to assume: those of some answer sets, and a few that may not exist.
            val atoms = scratch(text, emptyList(), SolveOptions(optimization = Optimization.IGNORE)).getOrNull().orEmpty()
                .flatMap { it.substringBefore(" cost ").split(" ") }.filter { it.isNotEmpty() }.distinct() + listOf("p1(1)", "p2(1,2)", "x(1)", "none(1)")
            repeat(r.nextInt(1, 5)) {
                val assumed = List(maxOf(0, r.nextInt(-1, 4))) { (if (r.nextBoolean()) "not " else "") + atoms.random(r) }
                val threads = if (r.nextInt(6) == 0) 3 else 1
                val options = SolveOptions(
                    optimization = if (r.nextInt(3) == 0) Optimization.IGNORE else Optimization.OPTIMAL,
                    optimizationStrategy = OptimizationStrategy.entries.random(r),
                    threads = threads,
                )
                val all = kasp { scratch(text, assumed, options).bind() }
                val clue = "seed $seed, assuming $assumed, $options\n$text"
                // One answer set: any of those expected, and none only if there is none.
                val one = kasp { session.solve(assumed.joinToString(), options.copy(models = 1)) }.map { "$it${cost(it)}" }.toList()
                searches++
                withClue(clue) { if (all.isEmpty()) one.shouldBeEmpty() else (one.single() in all || all.size == limit) shouldBe true }
                count("first answer sets")
                // Reading on takes the solver over, so that the next addition finds none.
                if (all.size == limit || r.nextInt(3) > 0) return@repeat
                val reading = Reading(clue, kasp { session.solve(assumed.joinToString(), options) }, all, shares = threads == 1 && ":~" !in text)
                val done = reading.read(if (r.nextBoolean()) 1000 else r.nextInt(1, 3))
                reading.search = ++searches
                count("answer sets", all.size)
                if (":~" in text) count("with weak constraints")
                if (assumed.isNotEmpty() && all.isNotEmpty()) count("under assumptions")
                if (threads > 1) count("on several threads")
                count("compared")
                if (!done) open += reading
            }
            // Go on with an earlier call, end it, or leave it.
            for (reading in open.shuffled(r).take(r.nextInt(3))) {
                when (r.nextInt(4)) {
                    0 -> reading.answers.close()
                    else -> {
                        if (reading.shares && reading.found.size == 1) count(if (reading.handedOver) "handed over" else if (reading.search == searches) "taken over" else "moved on")
                        reading.read(1000) shouldBe true
                    }
                }
                open -= reading
            }
        }
        open.forEach { if (it.shares && r.nextBoolean()) it.read(1000) shouldBe true else it.answers.close() }
    }

    test("random programs in random pieces: the answer sets, optima and costs of solving from scratch") {
        val config = fuzz(500, 0)
        for (i in 0 until config.iterations!!) run(config.seed!! + i)
        // The generator must not degenerate, and every way through the session must be taken.
        for ((what, least) in mapOf(
            "first answer sets" to 8000, "compared" to 2500, "answer sets" to 15_000, "errors" to 50, "with weak constraints" to 500,
            "under assumptions" to 300, "on several threads" to 300, "taken over" to 20, "moved on" to 50, "handed over" to 5, "kept engine" to 1500, "new engine" to 100,
            "extended grounder" to 700, "new grounder" to 1500,
        )) {
            withClue("$what in $counts") { (counts[what] ?: 0) shouldBeGreaterThan least }
        }
        Thread.getAllStackTraces().keys.filter { it.isAlive && it.name.startsWith("kasp-") }.map { it.name }.shouldBeEmpty()
    }
})

/**
 * Random statements in layers. The predicates `p0` ... in the heads of a later layer are mostly its own
 * (`p10` ...), and in the bodies partly.
 */
internal fun layeredProgram(r: Random): List<String> = (0 until r.nextInt(1, 4)).flatMap { layer ->
    fun rename(text: String, percent: Int) = Regex("p(?=\\d\\()").replace(text) { if (r.nextInt(100) < percent) "p$layer" else "p" }
    val lines = RandomProgram(r).text().lines().filter { it.isNotBlank() }
    if (layer == 0) return@flatMap lines.shuffled(r)
    lines.filterNot { it.startsWith("n(") || it.startsWith("s(") || it.startsWith("e(") && r.nextInt(10) > 0 }.take(5).map { line ->
        val neck = Regex(":[-~]| : ").find(line)?.range?.first ?: line.length
        rename(line.take(neck), 95) + rename(line.drop(neck), 60)
    }.shuffled(r)
}
