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
    /**
     * A text from pieces: strings are known text (at offsets 0, 1, ... of the whole), Ints, Booleans and nulls
     * holes (of two, four and two source characters: "42", "true", "$x").
     */
    fun text(vararg parts: Any?): AspText {
        var offset = 0
        return AspText(
            parts.map { p ->
                when (p) {
                    is String -> Piece.Known(p, IntArray(p.length) { offset + it }, IntArray(p.length) { offset + it + 1 }).also { offset += p.length }
                    is Int -> Piece.Hole(numeric = true, offset, offset + 2).also { offset += 2 }
                    is Boolean -> Piece.Hole(numeric = true, offset, offset + 4, boolean = true).also { offset += 4 }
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

    test("nothing after a hole that is not numeric is checked, but whether the text ends inside a statement") {
        findings("r(Y). p :- ", null, "). s(Z). t(") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 0, 5), Triple(Kind.INCOMPLETE, 22, 24))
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
        findings(" [false] #external e(X) : q(X,Y). [true] :- q(X,Y), Y < 2, X = Y.").shouldBeEmpty()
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

    test("trimIndent, trimMargin, trim, trimStart and trimEnd keep the source of each character and give what the standard library gives") {
        // Numeric holes (7) stand for "42" in the source; the strings mix line ends, tabs and unicode white space.
        val parts = Arb.element(
            listOf<Any>(" ", "  ", "\t", "|", "#", "\n", "\r", "\r\n", "a", "b.", "%", "\u00A0", "\u2003", "\u000B", "\u001C", "\u3000", "\u0085", "\u2028", 7, true),
        )
        val operations: List<Pair<String, Pair<(AspText) -> AspText?, (String) -> String>>> = listOf(
            "trimIndent" to ({ t: AspText -> t.trimIndent() } to { x: String -> x.trimIndent() }),
            "trimMargin" to ({ t: AspText -> t.trimMargin() } to { x: String -> x.trimMargin() }),
            "trimMargin(#)" to ({ t: AspText -> t.trimMargin("#") } to { x: String -> x.trimMargin("#") }),
            "trimMargin(| )" to ({ t: AspText -> t.trimMargin("| ") } to { x: String -> x.trimMargin("| ") }),
            "trim" to ({ t: AspText -> t.trim() } to { x: String -> x.trim() }),
            "trimStart" to ({ t: AspText -> t.trim(end = false) } to { x: String -> x.trimStart() }),
            "trimEnd" to ({ t: AspText -> t.trim(start = false) } to { x: String -> x.trimEnd() }),
        )
        checkAll(2000, Arb.list(parts, 0..24), Arb.element(operations)) { list, (name, operation) ->
            val (ours, library) = operation
            val source = list.joinToString("") { if (it is Int) "42" else if (it is Boolean) "true" else it as String }
            val result = ours(text(*list.toTypedArray())) ?: run {
                (name.startsWith("trimMargin") && (7 in list || true in list)) shouldBe true // a hole where the margin is looked for
                return@checkAll
            }
            result.pieces.joinToString("") { if (it is Piece.Known) it.text else if ((it as Piece.Hole).boolean) "true" else "42" } shouldBe library(source)
            result.pieces.filterIsInstance<Piece.Known>().all { k ->
                k.text.indices.all { i -> source[k.starts[i]] == k.text[i] || k.text[i] == '\n' }
            } shouldBe true
        }
        text("a", null).trimMargin() shouldBe null
        text("a", null).trimIndent() shouldBe null
        text(" a ", null).trim() shouldBe null
    }

    test("a known end after a hole that is not numeric is read alone") {
        findings(null, " p(X) :- q(X),") shouldBe listOf(Triple(Kind.INCOMPLETE, 3, 16))
        StatementChecks.endsInsideStatement(text(null, " p(X) :- q(X),")) shouldBe true
        StatementChecks.endsInsideStatement(text("a(", null, " p(X).")) shouldBe false
        StatementChecks.endsInsideStatement(text("a(", null)) shouldBe false
    }

    test("a hole inside an ASP string or comment does not make the known end after it unfinished") {
        fun open(vararg parts: Any?) = StatementChecks.endsInsideStatement(text(*parts))
        open("person(\"", null, "\").") shouldBe false
        open("p(f(\"", null, "\")).") shouldBe false
        open("%* about ", null, " *% p.") shouldBe false
        open("%* ", null, "*% p.") shouldBe false
        open("p. % about ", null, " and (more") shouldBe false
        open("p. % about ", null, "\nq(X) :- r(X),") shouldBe true
        open("q. ", null, " p(X) :- q(X),") shouldBe true
        open("p(X) :- q(X", null, "\n% a", null, "ment. with dots\n") shouldBe false // the rest is in a comment
        open("p(X) :- q(X", null, "% a ", null, "and (more") shouldBe false
        open("person(\"", null, "\"). p(X) :- q(X),") shouldBe false // a '"' after the hole: not seen
        findings("person(\"", null, "\"). u(X).").shouldBeEmpty()
        // A trimmed text with a hole becomes one hole; with a '%' in its known parts it may open a comment.
        val trimmedComment = AspText(listOf(Piece.Hole(numeric = false, 0, 2, neutral = false), Piece.Known.at(" p(X) :- q(X),", 2, 16)))
        StatementChecks.endsInsideStatement(trimmedComment) shouldBe false
    }

    test("a Boolean hole reads as an identifier: an #external value, one token with what it touches") {
        findings("#external on. [", true, "]").shouldBeEmpty()
        StatementChecks.endsInsideStatement(text("#external on. [", true, "]")) shouldBe false
        findings("#external debug. [", true, "]\n#external verbose. [false]\np :- debug.").shouldBeEmpty()
        findings("[", true, "] :~ q. [1] u(X).") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 17, 22))
        findings("p(X", true, ") :- q(X). r(Y).") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 18, 23))
        findings("p :- ", true, ". s(Y).") shouldBe listOf(Triple(Kind.UNSAFE_RULE, 11, 16))
        findings("q(a). p(X) :- q(", true, "X).").shouldBeEmpty()
    }

    test("a '#' or '[' right before a hole at the start of a text") {
        findings("p :- #", null, "{X : d(X)} > 0.").shouldBeEmpty()
        findings("#", null).shouldBeEmpty()
        findings("[", null).shouldBeEmpty()
    }
})
