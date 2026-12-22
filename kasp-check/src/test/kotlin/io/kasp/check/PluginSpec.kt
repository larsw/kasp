package io.kasp.check

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.shouldBe
import io.kotest.matchers.collections.shouldContain
import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSeverity
import java.io.File

/**
 * Compiles snippets with the plug-in and compares its diagnostics, with their positions inside the strings.
 * An expected finding is given by its diagnostic, a piece of the source and the index in that piece of the
 * character it points at.
 */
class PluginSpec : FunSpec({
    val positions = """
        package snippets

        import io.kasp.AspModule
        import io.kasp.Kasp
        import io.kasp.aspModule
        import io.kasp.kasp

        const val COLORS = "color(red). color(green). color(blue)."
        const val BAD = "b(X) :- not a(X)."
        const val LIMIT = 3
        const val PREFIX = "c(" + "X)"

        fun raw() = aspModule {
            +""${'"'}
                col(X,C) :- node(X), color(C), not other(X,C).
                broken(X :- node(X).
            ""${'"'}
        }

        fun indented() = aspModule {
            +""${'"'}
                p(X) :- q(X).
                unsafe(Y) :- q(X).
            ""${'"'}.trimIndent()
        }

        fun margin() = aspModule {
            +""${'"'}
                |p(X) :- q(X).
                |r(X :- q(X).
            ""${'"'}.trimMargin()
        }

        fun escaped() = aspModule {
            +"say(\"a\\\"b\") :- node(X), Y > 1."
            +"t(\"x\"). u(\t1 2)."
        }

        fun concatenation(m: AspModule) {
            m += "a :- b. " + "c(X) :- d(Y)."
        }

        fun templates(limit: Int, name: String, flag: Boolean) = aspModule {
            rules("limit(${'$'}{limit}). bad(X) :- p(${'$'}{limit}). worse(Z) :- p(${'$'}flag).")
            rules("big(X) :- node(X), X > ${'$'}LIMIT. small(X) :- not node(X).")
            +"q(1). ${'$'}{name} r(X) :- s."
            +"r(X) :- s. ${'$'}name"
            +"${'$'}PREFIX :- d(1)."
        }

        fun constants() = aspModule {
            +COLORS
            +BAD
        }

        fun statements() = aspModule {
            +"p :- #count{X : q(X)}."
            +"[e.skills](E,S) :- q(E,S)."
            +"#include \"x.lp\"."
            +"p(a). q(b) & r."
            +"p(X) :- q(n)."
            +"p(X) :- q(Y), not r(n)."
            +":~ p(X). [1@1] :~ p. [X@1]"
            +"#external e(X) : d(X). [true]"
            +"p(\"a.b\"). %* c. d *% q(\"x\")."
            +"p :- #count{X : q(X), #sum{Y:r(Y)} > 1} > 0."
            +"{ a(X) : b(X) } :- c. { a(X) } :- c."
            schema("person", "name", "age")
            +"old(N) :- person(name: N, age: A), A > 70. young(N) :- not person(name: N)."
            +"inOslo(N) :- person(name: N, address.city: \"Oslo\")."
            +"[e.p](X) :- q(X)."
        }

        @Suppress("KASP_UNSAFE_RULE")
        fun suppressed() = aspModule {
            +"u(X)."
        }

        @Suppress("KASP_SYNTAX")
        fun suppressedOther() = aspModule {
            +"u(X). v(."
        }

        fun notModules(m: AspModule) = kasp {
            Kasp.solve("u(X).")
            m.rules(text())
        }

        fun text() = "u(X)."
    """.trimIndent()

    val open = """
        package snippets

        import io.kasp.AspModule

        fun split(m: AspModule) {
            m += "p(X) :- q(X),"
            m += "r(X). s(Y)."
            m.rules("t(X). u(Y).")
        }
    """.trimIndent()

    fun at(source: String, piece: String, index: Int = 0, nth: Int = 1): Pair<Int, Int> {
        var from = -1
        repeat(nth) { from = source.indexOf(piece, from + 1) }
        require(from >= 0) { "'$piece' not in the snippet" }
        val offset = from + index
        val line = source.substring(0, offset).count { it == '\n' } + 1
        val column = offset - source.lastIndexOf('\n', offset - 1)
        return line to column
    }

    // Without -Xreport-all-warnings, K2 reports no warnings when there are errors.
    // Open.kt in a compilation of its own: a text that ends inside a statement switches the checks off for the
    // whole compilation.
    val diagnostics = Compiler.compile(mapOf("Positions.kt" to positions), listOf("-Xreport-all-warnings")) +
        Compiler.compile(mapOf("Open.kt" to open), listOf("-Xreport-all-warnings"))

    fun found(file: String) = diagnostics.filter { File(it.file).name == file }.map { Triple(it.name, it.line, it.column) }

    fun expect(source: String, vararg findings: Triple<String, String, Int>) = findings.map { (name, piece, index) ->
        val (line, column) = at(source, piece, index)
        Triple(name, line, column)
    }

    test("no other diagnostics than kasp-check's") {
        diagnostics.filter { it.name == null && it.severity != CompilerMessageSeverity.WARNING && it.severity != CompilerMessageSeverity.INFO }.shouldBeEmpty()
    }

    test("findings and their positions inside the strings") {
        found("Positions.kt") shouldContainExactlyInAnyOrder expect(
            positions,
            Triple("KASP_SYNTAX", "broken(X :-", 9), // the token kasp's parser stops at, in a raw string
            Triple("KASP_UNSAFE_RULE", "unsafe(Y)", 0), // the statement, in a raw string with trimIndent
            Triple("KASP_SYNTAX", "|r(X :-", 5), // trimMargin is applied, positions stay in the source
            Triple("KASP_UNSAFE_RULE", "say(", 0), // escapes before the statement
            Triple("KASP_SYNTAX", "\\t1 2", 4), // after an escape
            Triple("KASP_UNSAFE_RULE", "c(X) :- d(Y)", 0), // the second string of a concatenation
            Triple("KASP_UNSAFE_RULE", "small(X)", 0), // after a constant in a template
            Triple("KASP_UNSAFE_RULE", "r(X) :- s. \$name", 0), // before a template that is not known
            Triple("KASP_UNSAFE_RULE", "+BAD", 1), // a const val: at the place it is used
            Triple("KASP_UNSAFE_RULE", "\$PREFIX :- d(1)", 1), // a const val in a template
            Triple("KASP_GROUNDING", "p :- #count{X : q(X)}.", 0),
            Triple("KASP_NAVIGATION", "[e.skills](E,S)", 0),
            Triple("KASP_SYNTAX", "#include", 0),
            Triple("KASP_SYNTAX", "& r.", 0), // a character the lexer rejects
            Triple("KASP_UNSAFE_RULE", "p(X) :- q(Y), not r(n).", 0), // a constant in a negative literal binds nothing
            Triple("KASP_UNSAFE_RULE", ":~ p. [X@1]", 0),
            Triple("KASP_SYNTAX", "#sum{", 0),
            Triple("KASP_UNSAFE_RULE", "{ a(X) } :- c.", 0),
            Triple("KASP_UNSAFE_RULE", "young(N)", 0), // named notation binds as positional
            Triple("KASP_NAVIGATION", "[e.p](X)", 0),
            Triple("KASP_UNSAFE_RULE", "u(X). v(.", 0), // in suppressedOther: only the syntax error is suppressed
        )
    }

    test("a text that ends inside a statement is a warning, and then no other text of the compilation is checked") {
        found("Open.kt") shouldContainExactlyInAnyOrder expect(
            open,
            Triple("KASP_INCOMPLETE", "p(X) :- q(X),", 0),
        )
        diagnostics.single { it.name == "KASP_INCOMPLETE" }.severity shouldBe CompilerMessageSeverity.WARNING
    }

    test("a call that does not resolve is no text: rules(5) neither warns nor switches the checks off") {
        val header = "package snippets\n\nimport io.kasp.aspModule\n\n"
        val found = Compiler.compile(
            mapOf(
                "Typo.kt" to header + "fun typo() = aspModule { rules(5) }\n",
                "Unsafe.kt" to header + "fun unsafe() = aspModule { +\"p(X) :- q(Y).\" }\n",
            ),
            listOf("-Xreport-all-warnings"),
        )
        found.mapNotNull { it.name } shouldBe listOf("KASP_UNSAFE_RULE")
    }

    test("the messages name the diagnostic and say what kasp would say") {
        val syntax = diagnostics.first { it.name == "KASP_SYNTAX" && "broken" !in it.message }
        syntax.message shouldBe "ASP syntax error: expected ')' but found ':-' [KASP_SYNTAX]"
        syntax.isError shouldBe true
        diagnostics.map { it.message } shouldContain "ASP: unsafe variable(s) Y in rule: unsafe(Y) :- q(X). [KASP_UNSAFE_RULE]"
    }

    test("with severity=warning every finding is a warning") {
        val warned = Compiler.compile(mapOf("Positions.kt" to positions), listOf("-P", "plugin:io.kasp.check:severity=warning"))
        warned.none { it.isError } shouldBe true
        warned.filter { it.name != null }.map { Triple(it.name, it.line, it.column) } shouldContainExactlyInAnyOrder found("Positions.kt")
        warned.filter { it.name != null }.all { it.severity == CompilerMessageSeverity.WARNING } shouldBe true
    }
})
