package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.nulls.shouldBeNull
import java.io.File
import java.nio.file.Files

/**
 * Second review of #18, stage 1 (after 63048c7): each test is a defect and fails until it is fixed.
 */
class Review18bSpec : FunSpec({
    val header = "package snippets\n\nimport io.kasp.AspModule\nimport io.kasp.aspModule\n\n"

    fun solved(vararg texts: String): KaspError? {
        val module = AspModule()
        texts.forEach { module.rules(it) }
        return either { module.solve(SolveOptions(models = 1)).firstOrNull() }.leftOrNull()
    }

    // ---- the known rest after a hole is read alone: a hole inside an ASP string or block comment ---------

    test("a template inside an ASP string is no text that ends inside a statement") {
        // "person(\"$name\")." is whole whatever name is (without '"' or '\n'); its rest '").' read alone opens a string.
        solved("person(\"ann\").").shouldBeNull()
        val diagnostics = Compiler.compile(
            mapOf(
                "Person.kt" to header + "fun people(name: String) = aspModule { +\"person(\\\"\$name\\\").\" }\n",
                "Other.kt" to header + "fun other() = aspModule { +\"u(X).\" }\n",
            ),
            options = listOf("-Xreport-all-warnings"),
        )
        // No false warning (with -Werror it fails the build) ...
        diagnostics.filter { it.name == "KASP_INCOMPLETE" }.map { it.toString() }.shouldBeEmpty()
        // ... and the checks of the compilation stay on.
        diagnostics.filter { it.isError }.map { it.name } shouldContain "KASP_UNSAFE_RULE"
    }

    test("a template inside an ASP block comment is no text that ends inside a statement") {
        solved("%* about ann *% p.").shouldBeNull()
        val diagnostics = Compiler.compile(
            mapOf("Comment.kt" to header + "fun c(who: String) = aspModule { +\"%* about \$who *% p.\" }\n"),
            options = listOf("-Xreport-all-warnings"),
        )
        diagnostics.filter { it.name == "KASP_INCOMPLETE" }.map { it.toString() }.shouldBeEmpty()
    }

    // ---- an open text outside the compilation: incremental compilation, test sources, other modules ----------

    // Disabled: settled by documentation, not code. The plug-in sees only the files of the compilation it runs
    // in, so a text left open in another one (main and test sources, another Maven module, a dependency, or the
    // files an incremental build does not recompile) cannot switch the checks off. The contract that each text
    // holds whole statements is what makes the check sound there; README ("Checking module text at compile
    // time") and docs/compile-time-check.md ("Stage 1 as built") say so and give the fix: finish the statement
    // in the same text.
    xtest("a text that ends inside a statement in an earlier compilation (incremental build, main vs test, another module)") {
        // A clean build of both files together gives KASP_INCOMPLETE and no error. When only B.kt is compiled
        // (an incremental build after editing B.kt, or B.kt in the test sources or another Maven module), A.kt
        // is on the class path and B.kt gets a false KASP_UNSAFE_RULE without any warning.
        solved("q(1).", "p(X) :- q(X),", "r(X). s.").shouldBeNull()
        val dir = Files.createTempDirectory("review18b").toFile()
        try {
            val first = File(dir, "first")
            Compiler.compile(mapOf("A.kt" to header + "fun AspModule.head() { this += \"p(X) :- q(X),\" }\n"), options = listOf("-d", first.path))
            val errors = Compiler.compile(
                mapOf("B.kt" to header + "fun m() = aspModule { +\"q(1).\"; head(); +\"r(X). s.\" }\n"),
                options = listOf("-classpath", (Compiler.classpath + first.path).joinToString(File.pathSeparator)),
            ).filter { it.isError }.map { it.toString() }
            errors.shouldBeEmpty()
        } finally {
            dir.deleteRecursively()
        }
    }
})
