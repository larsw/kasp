package io.kasp

import arrow.core.raise.either
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeIn
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThanOrEqual
import io.kotest.matchers.ints.shouldBeInRange
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldStartWith
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll

/** Fragments of ASP syntax, so that random token sequences get deep into the parser. */
private val tokens = Arb.of(
    "p", "q(X)", "r(a,1)", "X", "_", "1", "-", "..", "(", ")", "{", "}", "[", "]", ",", ";", ".", ":", ":-", ":~",
    "|", "not", "#count", "#sum", "#min", "#show", "#const", "#inf", "=", "!=", "<", "<=", "+", "*", "**", "/", "\\",
    "@", "\"s\"", "\"", "%", "%*", "*%", "\n", "v", "9999999999999999999",
)

private val sourceTexts: Arb<String> = Arb.choice(
    Arb.list(tokens, 0..25).map { it.joinToString(" ") },
    Arb.list(tokens, 0..25).map { it.joinToString("") },
    Arb.string(0..40, Codepoint.printableAscii()),
)

/** A rule `h(H) :- p(P), not n(N).` with the given variables in each place. */
private data class SafetyCase(val head: Set<String>, val pos: Set<String>, val neg: Set<String>) {
    val text: String = buildString {
        append("h(${(head + "c").joinToString(",")})")
        val body = listOf("p(${(pos + "c").joinToString(",")})", "not n(${(neg + "c").joinToString(",")})")
        append(" :- ${body.joinToString(", ")}.")
    }
    val unbound: Set<String> = (head + neg) - pos
}

private val variables = Arb.set(Arb.of("X", "Y", "Z", "W"), 0..3)
private val safetyCases = Arb.bind(variables, variables, variables, ::SafetyCase)

internal class ErrorPropertySpec : FunSpec({

    test("the parser never throws: bad input is a ParseError located inside the text") {
        checkAll(3000, sourceTexts) { text ->
            either { Kasp.parse(text) }.onLeft { e ->
                withClue("$text\n$e") {
                    val p = e.shouldBeInstanceOf<KaspError.ParseError>()
                    val lines = text.split('\n')
                    p.line shouldBeInRange 1..lines.size
                    p.column shouldBeInRange 1..lines[p.line - 1].length + 1
                    p.message shouldStartWith "parse error at ${p.line}:${p.column}: "
                    KaspException(p).message shouldBe p.message
                }
            }
        }
    }

    test("a rule is safe exactly when its positive body binds every variable") {
        checkAll(1000, safetyCases) { case ->
            val result = either { Kasp.solve("p(c,c). ${case.text}") }
            withClue(case.text) {
                if (case.unbound.isEmpty()) {
                    result.shouldBeRight()
                } else {
                    val e = result.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
                    e.variables.shouldNotBeEmpty()
                    e.variables.forEach { it shouldBeIn case.unbound }
                    // With a safe negative body, exactly the unbound head variables are reported.
                    if (case.neg.all { it in case.pos }) e.variables shouldBe case.unbound
                    e.message shouldContain e.variables.sorted().joinToString()
                    e.message shouldContain "h("
                }
            }
        }
    }

    test("all unsafe rules of a program are reported together, in order") {
        checkAll(300, Arb.list(safetyCases, 1..5)) { cases ->
            val result = either { Kasp.solve(cases.joinToString("\n") { it.text }) }
            val unsafe = cases.filter { it.unbound.isNotEmpty() }
            withClue(cases.joinToString("\n") { it.text }) {
                when (unsafe.size) {
                    0 -> result.shouldBeRight()
                    1 -> result.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
                    else -> {
                        val many = result.shouldBeLeft().shouldBeInstanceOf<KaspError.Many>()
                        many.errors.size shouldBe unsafe.size
                        many.message.lines().size shouldBeGreaterThanOrEqual unsafe.size
                        many.message shouldBe many.errors.joinToString("\n") { it.message }
                    }
                }
            }
        }
    }

    test("named notation on an undeclared predicate reports the missing schema") {
        checkAll(200, Arb.of("p", "q", "edge", "rome"), Arb.of("x", "name", "a1")) { predicate, column ->
            val e = either { Kasp.solve("h :- $predicate($column: 1).") }.shouldBeLeft()
            withClue(e) { e.message shouldContain predicate }
        }
    }

    test("schema errors name the predicate, the column and the known columns") {
        checkAll(200, Arb.int(1..4), Arb.of("x", "y", "zz")) { arity, column ->
            val columns = (1..arity).map { "c$it" }
            val module = aspModule {
                schema("p", *columns.toTypedArray())
                rules("h :- p($column: 1).")
            }
            val e = either { module.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownColumn>()
            e.message shouldBe "predicate 'p' has no column '$column' (columns: ${columns.joinToString()})"
        }
    }
})
