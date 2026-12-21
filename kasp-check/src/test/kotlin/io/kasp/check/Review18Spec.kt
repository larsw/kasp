package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kotest.assertions.throwables.shouldNotThrowAny
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.nulls.shouldBeNull

/**
 * Review of #18, stage 1: each test is a defect, and fails until it is fixed. A module that kasp solves
 * without error must get no error from the plug-in (no false errors), and the plug-in must not fail a
 * compilation by itself.
 */
class Review18Spec : FunSpec({
    val header = "package snippets\n\nimport io.kasp.AspModule\nimport io.kasp.aspModule\n\n"

    fun errors(vararg files: Pair<String, String>) =
        Compiler.compile(files.toMap().mapValues { header + it.value }).filter { it.isError }.map { it.toString() }

    /** What kasp says when a module with [texts] is solved: null if it solves. */
    fun solved(vararg texts: String): KaspError? {
        val module = AspModule()
        texts.forEach { module.rules(it) }
        return either { module.solve(SolveOptions(models = 1)).firstOrNull() }.leftOrNull()
    }

    // ---- trimIndent and trim are not neutral where the text goes on: no false errors ----------------

    test("trimIndent drops the last line break, so a % comment runs into the next literal") {
        // At run time the text is "d(1). % the domainu(X)." and u(X) is part of the comment.
        solved("""
            d(1). % the domain
        """.trimIndent() + "u(X).").shouldBeNull()
        errors(
            "TrimComment.kt" to "fun m() = aspModule {\n    +(\"\"\"\n        d(1). % the domain\n    \"\"\".trimIndent() + \"u(X).\")\n}\n",
        ).shouldBeEmpty()
    }

    test("trimIndent drops the white space between two tokens that the next literal completes") {
        // At run time "d(1." + ".2)." is d(1..2).
        solved("""
            d(1.
        """.trimIndent() + ".2).").shouldBeNull()
        errors(
            "TrimDots.kt" to "fun m() = aspModule {\n    +(\"\"\"\n        d(1.\n    \"\"\".trimIndent() + \".2).\")\n}\n",
        ).shouldBeEmpty()
    }

    test("trim drops white space between tokens too") {
        solved("d(1. ".trim() + ".2).").shouldBeNull()
        errors("Trim.kt" to "fun m() = aspModule { +(\"d(1. \".trim() + \".2).\") }\n").shouldBeEmpty()
    }

    test("trimIndent turns a lone \\r into a line break, which ends a % comment") {
        // At run time: "p :- q % note\n.\nq." is p :- q. and q.
        solved("p :- q % note\r.\nq.".trimIndent()).shouldBeNull()
        errors("Cr.kt" to "fun m() = aspModule { +\"p :- q % note\\r.\\nq.\".trimIndent() }\n").shouldBeEmpty()
    }

    // ---- texts that end inside a statement ---------------------------------------------------------

    test("a text that ends inside a statement in another file is continued by a text that the plug-in checks") {
        // A.kt gets KASP_INCOMPLETE, and B.kt is checked all the same: r(X) is safe in the module.
        solved("q(1).", "p(X) :- q(X),", "r(X). s.").shouldBeNull()
        errors(
            "A.kt" to "fun AspModule.head() { this += \"p(X) :- q(X),\" }\n",
            "B.kt" to "fun m() = aspModule { +\"q(1).\"; head(); +\"r(X). s.\" }\n",
        ).shouldBeEmpty()
    }

    test("a text whose known end is inside a statement, after a template hole, is taken as whole") {
        // No KASP_INCOMPLETE for the first text, and the second, which continues it, is checked.
        solved("a. p(X) :- q(X),", "r(X). q(1).").shouldBeNull()
        errors(
            "Hole.kt" to "val s = \"a.\"\nfun m() = aspModule { +\"\$s p(X) :- q(X),\"; +\"r(X). q(1).\" }\n",
        ).shouldBeEmpty()
    }

    // ---- the plug-in must not fail by itself -------------------------------------------------------

    test("a '#' right before a template hole at the start of a text: no KASP_CHECK_FAILED") {
        solved("p :- #count{X : d(X)} > 0. d(1).").shouldBeNull()
        val diagnostics = Compiler.compile(
            mapOf("Hash.kt" to header + "val fn = \"count\"\nfun m() = aspModule { +\"p :- #\$fn{X : d(X)} > 0. d(1).\" }\n"),
        )
        diagnostics.filter { it.name == "KASP_CHECK_FAILED" }.map { it.toString() }.shouldBeEmpty()
    }

    test("a deeply nested term does not crash the compiler (StackOverflowError is not caught)") {
        val depth = 3000
        val term = "f(".repeat(depth) + "1" + ")".repeat(depth)
        shouldNotThrowAny {
            Compiler.compile(mapOf("Deep.kt" to header + "fun m() = aspModule { +\"p($term).\" }\n"))
        }
    }
})
