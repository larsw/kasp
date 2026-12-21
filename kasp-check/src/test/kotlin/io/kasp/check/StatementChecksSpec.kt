package io.kasp.check

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.arbitrary.element
import io.kotest.property.arbitrary.list
import io.kotest.property.checkAll

/** The checks of the core on texts made by hand: what is checked, what is skipped, and where findings are. */
class StatementChecksSpec : FunSpec({
    /** A text from pieces: strings are known text (at offsets 0, 1, ... of the whole), Ints and nulls holes. */
    fun text(vararg parts: Any?): AspText {
        var offset = 0
        return AspText(
            parts.map { p ->
                when (p) {
                    is String -> Piece.Known(p, IntArray(p.length) { offset + it }, IntArray(p.length) { offset + it + 1 }).also { offset += p.length }
                    is Int -> Piece.Hole(numeric = true, offset, offset + 2).also { offset += 2 }
                    else -> Piece.Hole(numeric = false, offset, offset + 2).also { offset += 2 }
                }
            },
        )
    }

    fun findings(vararg parts: Any?, boundsKnown: Boolean = true) =
        StatementChecks.check(text(*parts), boundsKnown).map { Triple(it.kind, it.start, it.end) }

    test("each statement on its own: the first error of a statement, at its token or over the statement") {
        findings("p(X :- q. r(Y). s(a).") shouldBe listOf(Triple(Kind.SYNTAX, 4, 5), Triple(Kind.UNSAFE_RULE, 10, 15))
    }

    test("a '.' in a column name or navigation path does not end a statement") {
        findings("a(N) :- person(name: N, address.city: \"Oslo\"). b(X) :- [e.p.q](X, Y), Y > 1.").shouldBeEmpty()
    }

    test("dots in strings and comments, intervals, weights and external values") {
        findings("p(\"a.b\"). %* x. y *% q(1..2). % z.\n :~ q(X). [1@1, X] #external e(X) : q(X). [true] r.").shouldBeEmpty()
    }

    test("a statement with a numeric hole is not checked; the next ones are") {
        findings("p(X) :- q(", 1, "). r(Y).") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 15, 20))
    }

    test("nothing after a hole that is not numeric is checked, not even the end of the text") {
        findings("r(Y). p :- ", null, "). s(Z). t(") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 0, 5))
    }

    test("a statement or rejected character right before a hole is not checked: the lexer looks ahead") {
        findings("p(a).\n#", null, "show p/1.").shouldBeEmpty()
        findings("p(1.", null, "3).").shouldBeEmpty()
        findings("p(a) :- q(a) !", null, "= 1.").shouldBeEmpty()
        findings("p(a). #", 1, ".").shouldBeEmpty()
        findings("p(a). x !", 1, ".").shouldBeEmpty()
        findings("p(a). x ! ", null) shouldBe listOf(Triple(Kind.SYNTAX, 8, 9))
    }

    test("no statement is checked if another text may end inside a statement") {
        findings("r(Y). s(Z).", boundsKnown = false) shouldBe emptyList()
        findings("r(Y :- . s(Z).", boundsKnown = false) shouldBe emptyList()
        findings("]. r(Y).", boundsKnown = false) shouldBe emptyList()
        findings("r(Y). s(", boundsKnown = false) shouldBe listOf(Triple(Kind.INCOMPLETE, 6, 8))
    }

    test("a text that begins with what may be the value of an #external declaration before it") {
        findings("[true] p(X).").shouldBeEmpty()
        findings("[e.p](X) :- q(X).") shouldBe listOf(Triple(Kind.NAVIGATION, 0, 17))
    }

    test("a text that ends inside a statement, string or comment is a warning from where that begins") {
        findings("a. p(X) :- q(X),") shouldBe listOf(Triple(Kind.INCOMPLETE, 3, 16))
        findings("a. p(\"x). q.") shouldBe listOf(Triple(Kind.INCOMPLETE, 3, 12))
        findings("a. %* x.") shouldBe listOf(Triple(Kind.INCOMPLETE, 3, 8))
        findings(":~ p. ") shouldBe listOf(Triple(Kind.INCOMPLETE, 0, 6))
        StatementChecks.endsInsideStatement(text("a. b(")) shouldBe true
        StatementChecks.endsInsideStatement(text("a. b(", null)) shouldBe false
        StatementChecks.endsInsideStatement(text("a. % b(")) shouldBe false
    }

    test("a character the lexer rejects, unless a hole is in its statement before it") {
        findings("a. b & c.") shouldBe listOf(Triple(Kind.SYNTAX, 5, 6))
        findings("a. #", 1, "x & c.").shouldBeEmpty()
    }

    test("a constant where it could bind a variable may make a statement safe (#const n = X.)") {
        findings("p(X) :- q(n). p(X) :- Y = n, r(Y). p(X) :- #count{ Z : q(Z, a) } = n.").shouldBeEmpty()
        findings("p(X) :- q(Y), not r(n), X != n.") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 0, 31))
    }

    test("aggregates without comparison, nested aggregates, navigation in heads, #include") {
        findings("p :- #count{ X : q(X) }.").map { it.first } shouldBe listOf(Kind.GROUNDING)
        findings("p :- #count{ X : q(X), #sum{ Y : r(Y) } > 1 } > 0.").map { it.first } shouldBe listOf(Kind.SYNTAX)
        findings("{ [e.p](X) } :- q(X).").map { it.first } shouldBe listOf(Kind.NAVIGATION)
        findings("#include \"a.lp\".").map { it.first } shouldBe listOf(Kind.SYNTAX)
    }

    test("named notation binds as positional notation does") {
        findings("p(N) :- person(name: N). q(N) :- not person(name: N).") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 25, 53))
    }

    test("trimMargin keeps the source of each character and gives what the standard library gives") {
        val chars = Arb.element(listOf(" ", "\t", "|", "#", "\n", "\r", "\r\n", "a", "b."))
        checkAll(500, Arb.list(chars, 0..24), Arb.element(listOf("|", "#", "ab", "| "))) { parts, prefix ->
            val s = parts.joinToString("")
            val trimmed = text(s).trimMargin(prefix)!!.pieces.single() as Piece.Known
            trimmed.text shouldBe s.trimMargin(prefix)
            trimmed.text.indices.all { i -> s[trimmed.starts[i]] == trimmed.text[i] || trimmed.text[i] == '\n' } shouldBe true
        }
        text("a", 1).trimMargin() shouldBe null
    }
})
