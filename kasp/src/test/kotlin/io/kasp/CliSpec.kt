package io.kasp

import io.kasp.cli.parseArguments
import io.kasp.cli.run
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.core.spec.style.FunSpec
import io.kotest.engine.spec.tempdir
import io.kotest.engine.spec.tempfile
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.string.shouldStartWith
import java.io.ByteArrayOutputStream
import java.io.PrintStream

internal class CliSpec : FunSpec({

    data class Result(val status: Int, val out: String, val err: String)

    fun kasp(vararg args: String, stdin: String = ""): Result {
        val out = ByteArrayOutputStream()
        val err = ByteArrayOutputStream()
        val command = parseArguments(args.toList()).shouldBeRight()
        val status = run(command, PrintStream(out, true), PrintStream(err, true)) { stdin }
        return Result(status, out.toString().trim(), err.toString().trim())
    }

    test("reads the program from standard input and prints one answer set by default") {
        val r = kasp(stdin = "a | b. c :- a.")
        r.status shouldBe 0
        r.out.lines().first() shouldBe "Answer: 1"
        r.out shouldContain "SATISFIABLE"
        r.out shouldContain "Models: 1"
    }

    test("-n 0 enumerates all answer sets; files are concatenated") {
        val rules = tempfile(suffix = ".lp").apply { writeText("{ p(1..n) }.") }
        val constraint = tempfile(suffix = ".lp").apply { writeText(":- p(1), p(2).") }
        val r = kasp("-n", "0", "-c", "n=2", rules.path, constraint.path)
        r.out shouldContain "Models: 3"
    }

    test("#include reads a file relative to the including file, or to the working directory") {
        val dir = tempdir()
        dir.resolve("lib").mkdir()
        dir.resolve("lib/rules.lp").writeText("#include \"facts.lp\". q(X) :- p(X).")
        dir.resolve("lib/facts.lp").writeText("p(1..n).")
        val main = dir.resolve("main.lp").apply { writeText("#include \"lib/rules.lp\".\n#const n = 2.") }
        kasp(main.path).out.lines()[1] shouldBe "p(1) p(2) q(1) q(2)"
        kasp(stdin = "#include \"${dir.resolve("lib/rules.lp").path}\". #const n = 1.").out.lines()[1] shouldBe "p(1) q(1)"
        kasp(stdin = "#include \"nowhere/at/all.lp\".").let {
            it.status shouldBe 1
            it.err shouldStartWith "kasp: parse error at 1:1: cannot include \"nowhere/at/all.lp\""
        }
    }

    test("optimization output") {
        val r = kasp("-n", "0", stdin = "{ a; b }. :~ a. [1@1] :~ not b. [2@1] :- not a, not b.")
        r.out.lines() shouldBe listOf("Answer: 1", "b", "Optimization: 0", "SATISFIABLE", "OPTIMUM FOUND", "Models: 1")
    }

    test("--opt-mode chooses how weak constraints are used, in any letter case") {
        val program = "{ a; b }. :~ a. [1@1] :~ not b. [2@1] :- not a, not b."
        kasp("-n", "0", "--opt-mode", "ignore", stdin = program).out.lines().filter { it.startsWith("Optimization") }.sorted() shouldBe
            listOf("Optimization: 0", "Optimization: 1", "Optimization: 3")
        kasp("-n", "0", "--opt-mode", "improving", stdin = program).out shouldNotContain "OPTIMUM FOUND"
        kasp("-n", "0", "--opt-mode", "Optimal", stdin = program).out shouldContain "OPTIMUM FOUND"
        parseArguments(listOf("--opt-mode", "bogus")).shouldBeLeft() shouldBe "unknown optimization mode 'bogus'"
    }

    test("--opt-strategy chooses branch and bound or core-guided optimization") {
        val program = "{ a; b }. :~ a. [1@1] :~ not b. [2@1] :- not a, not b."
        for (strategy in listOf("bb", "core", "CORE")) {
            kasp("-n", "0", "--opt-strategy", strategy, stdin = program).out.lines() shouldBe
                listOf("Answer: 1", "b", "Optimization: 0", "SATISFIABLE", "OPTIMUM FOUND", "Models: 1")
        }
        parseArguments(emptyList()).shouldBeRight().strategy shouldBe OptimizationStrategy.CORE_GUIDED
        parseArguments(listOf("--opt-strategy=core")).shouldBeRight().strategy shouldBe OptimizationStrategy.CORE_GUIDED
        parseArguments(listOf("--opt-strategy", "bb")).shouldBeRight().strategy shouldBe OptimizationStrategy.BRANCH_AND_BOUND
        parseArguments(listOf("--opt-strategy", "usc")).shouldBeLeft() shouldBe "unknown optimization strategy 'usc' (expected bb or core)"
        kasp("--help").out shouldContain "--opt-strategy"
    }

    test("unsatisfiable programs") {
        kasp(stdin = "a :- not a.").out shouldContain "UNSATISFIABLE"
    }

    test("--ground prints the simplified ground program") {
        kasp("--ground", stdin = "p(1..2). q(X) :- p(X).").out.lines().toSet() shouldBe
            setOf("p(1).", "p(2).", "q(1).", "q(2).")
    }

    test("--ground-threads grounds on other threads than -t; output and answer sets stay the same") {
        val program = "node(1..300). edge(X,Y) :- node(X), node(Y), X < Y, (X*7919 + Y*104729) \\ 300 < 2.\n" +
            "{ in(X) } :- node(X). :- edge(X,Y), in(X), in(Y). #show in/1."
        parseArguments(emptyList()).shouldBeRight().groundingThreads shouldBe 0
        parseArguments(listOf("--ground-threads", "4")).shouldBeRight().groundingThreads shouldBe 4
        parseArguments(listOf("--ground-threads=2", "-t", "3")).shouldBeRight().let { it.groundingThreads to it.threads } shouldBe (2 to 3)
        parseArguments(listOf("--ground-threads", "0")).shouldBeLeft() shouldBe "--ground-threads expects a positive number"
        kasp("--ground", "--ground-threads", "4", stdin = program).out shouldBe kasp("--ground", stdin = program).out
        kasp("-n", "20", "--ground-threads", "4", stdin = program).let { r ->
            r.out shouldBe kasp("-n", "20", stdin = program).out
            r.out shouldContain "Models: 20"
        }
        kasp("--help").out shouldContain "--ground-threads"
    }

    test("errors, unreadable files and usage") {
        kasp(stdin = "p(X) :-").let {
            it.status shouldBe 1
            it.err shouldContain "parse error"
        }
        parseArguments(listOf("--frobnicate")).shouldBeLeft() shouldContain "unknown option"
        parseArguments(listOf("-n", "many")).shouldBeLeft() shouldContain "non-negative"
        kasp("--help").out shouldContain "usage: kasp"
        val missing = tempdir().resolve("missing.lp").path
        kasp(missing).let {
            it.status shouldBe 1
            it.err shouldStartWith "kasp: $missing"
        }
    }
})
