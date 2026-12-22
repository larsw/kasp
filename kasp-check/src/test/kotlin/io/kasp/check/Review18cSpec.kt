package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.nulls.shouldBeNull

/**
 * Third review of #18, stage 1 (after 5a80781): each test is a defect and fails until it is fixed.
 */
class Review18cSpec : FunSpec({
    val header = "package snippets\n\nimport io.kasp.AspModule\nimport io.kasp.aspModule\n\n"

    fun solved(vararg texts: String): KaspError? {
        val module = AspModule()
        texts.forEach { module.rules(it) }
        return either { module.solve(SolveOptions(models = 1)).firstOrNull() }.leftOrNull()
    }

    fun compile(vararg files: Pair<String, String>) =
        Compiler.compile(files.associate { (n, t) -> n to header + t }, options = listOf("-Xreport-all-warnings"))

    test("a Boolean template as the value of an #external is no text that ends inside a statement") {
        // A Boolean hole is numeric and assembled as `0`: `[0]` is no value, so it reads as an unfinished statement.
        solved("#external on. [true]").shouldBeNull()
        solved("#external on. [false]").shouldBeNull()
        val diagnostics = compile(
            "Ext.kt" to "fun ext(initial: Boolean) = aspModule { +\"#external on. [\$initial]\" }\n",
            "Other.kt" to "fun other() = aspModule { +\"u(X).\" }\n",
        )
        diagnostics.filter { it.name == "KASP_INCOMPLETE" }.map { it.toString() }.shouldBeEmpty()
        diagnostics.filter { it.isError }.map { it.name } shouldContain "KASP_UNSAFE_RULE"
    }

    test("a Boolean template as the value of an #external does not make the next #external with a value a syntax error") {
        // `[0]` is no value: the next declaration's `[false]` is read as starting a statement of its own.
        solved("#external debug. [true]\n#external verbose. [false]\np :- debug.").shouldBeNull()
        val diagnostics = compile(
            "Ext.kt" to "fun ext(debug: Boolean) = aspModule { +\"#external debug. [\$debug]\\n#external verbose. [false]\\np :- debug.\" }\n",
        )
        diagnostics.filter { it.isError }.map { it.toString() }.shouldBeEmpty()
    }
})
