package io.kasp

import arrow.core.None
import arrow.core.Some
import io.kasp.cli.parseArguments
import io.kasp.cli.run
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.longs.shouldBeGreaterThan
import io.kotest.matchers.longs.shouldBeGreaterThanOrEqual
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.types.shouldBeInstanceOf
import java.io.ByteArrayOutputStream
import java.io.PrintStream
import kotlin.time.Duration

private fun pigeonhole(pigeons: Int): String = """
    pigeon(1..$pigeons). hole(1..${pigeons - 1}).
    1 { in(P,H) : hole(H) } 1 :- pigeon(P).
    :- in(P1,H), in(P2,H), P1 < P2.
""".trimIndent()

private fun SolveMonitor.stats(): SolveStatistics = statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value

internal class StatisticsSpec : FunSpec({

    test("statistics are absent before solving starts") {
        SolveMonitor().statistics() shouldBe None
    }

    test("a tiny program has sane sizes") {
        val monitor = SolveMonitor()
        kasp { Kasp.solve("a. b :- a. c | d :- b.", SolveOptions(models = 0, monitor = monitor)).toList() }.size shouldBe 2
        val s = monitor.stats()
        s.groundAtoms shouldBeGreaterThanOrEqual 4
        s.groundRules shouldBeGreaterThan 0
        // The facts a and b share the variable of true; c and d have their own.
        s.satVariables shouldBeGreaterThanOrEqual 3
        s.satClauses shouldBeGreaterThan 0
        (s.groundingTime >= Duration.ZERO) shouldBe true
        (s.solvingTime > Duration.ZERO) shouldBe true
    }

    test("an unsatisfiable pigeonhole instance needs conflicts, decisions and learning") {
        val monitor = SolveMonitor()
        kasp { Kasp.solve(pigeonhole(7), SolveOptions(monitor = monitor)).toList() } shouldBe emptyList()
        val s = monitor.stats()
        s.conflicts shouldBeGreaterThan 0
        s.decisions shouldBeGreaterThan 0
        s.learntClauses shouldBeGreaterThan 0
    }

    test("unfounded-set checks and loop nogoods count positive loops") {
        val monitor = SolveMonitor()
        kasp { Kasp.solve("{ s }. a :- b. b :- a. a :- s.", SolveOptions(models = 0, monitor = monitor)).toList() }.size shouldBe 2
        val s = monitor.stats()
        s.unfoundedSetChecks shouldBeGreaterThan 0
        s.loopNogoods shouldBeGreaterThan 0
    }

    test("statistics are readable while a lazy sequence is consumed") {
        val monitor = SolveMonitor()
        val answers = kasp { Kasp.solve("{ p(1..8) }.", SolveOptions(models = 0, monitor = monitor)) }
        val afterGrounding = monitor.stats()
        afterGrounding.groundAtoms shouldBe 8
        afterGrounding.solvingTime shouldBe Duration.ZERO
        val iterator = answers.iterator()
        iterator.next()
        val first = monitor.stats()
        first.satVariables shouldBeGreaterThan 0
        (first.solvingTime > Duration.ZERO) shouldBe true
        iterator.next()
        monitor.stats().decisions shouldBeGreaterThanOrEqual first.decisions
    }

    test("statistics cover optimization") {
        val monitor = SolveMonitor()
        kasp { Kasp.solve("{ a; b }. :~ a. [1@1] :~ not b. [2@1]", SolveOptions(monitor = monitor)).toList() }.size shouldBe 1
        monitor.stats().satVariables shouldBeGreaterThan 0
    }

    test("CLI --stats writes statistics to standard error only") {
        fun cli(vararg args: String): Pair<String, String> {
            val out = ByteArrayOutputStream()
            val err = ByteArrayOutputStream()
            val command = parseArguments(args.toList()).shouldBeRight()
            run(command, PrintStream(out, true), PrintStream(err, true)) { pigeonhole(6) } shouldBe 0
            return out.toString() to err.toString()
        }
        val (plainOut, plainErr) = cli()
        val (out, err) = cli("--stats")
        out shouldBe plainOut
        plainErr shouldBe ""
        out shouldNotContain "conflicts"
        for (name in listOf("grounding time", "solving time", "ground atoms", "ground rules", "sat variables", "sat clauses", "conflicts", "decisions", "restarts", "learnt clauses", "unfounded-set checks", "loop nogoods")) {
            err shouldContain "$name: "
        }
    }
})
