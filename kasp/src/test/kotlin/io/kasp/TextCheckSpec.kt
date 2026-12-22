package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

/** The entry points for kasp-check: statements of a text, and the errors of statements before grounding. */
@OptIn(KaspInternalApi::class)
class TextCheckSpec : FunSpec({
    fun statements(text: String) = TextCheck.statements(text).let { s -> s.ranges.map { text.substring(it) } to s.rest }

    fun errors(text: String) = TextCheck.compileErrors(either { parseProgram(text) }.getOrNull()!!.statements)

    test("statements end with a '.' outside navigation paths and column names, with their weights and values") {
        statements("a. %* b. *% p(\"c.d\") :- [e.f](X), q(g.h: X). :~ r. [1@2] #external s. [true] #external t.") shouldBe
            (listOf("a.", "p(\"c.d\") :- [e.f](X), q(g.h: X).", ":~ r. [1@2]", "#external s. [true]", "#external t.") to TextCheck.Rest.None)
        statements("p(X :- q. r.") shouldBe (listOf("p(X :- q.", "r.") to TextCheck.Rest.None)
    }

    test("what comes after the last statement") {
        statements("a. b :- c,").second shouldBe TextCheck.Rest.Open(3)
        statements("a. :~ b.").second shouldBe TextCheck.Rest.Open(3)
        statements("a. b(\"c).").second shouldBe TextCheck.Rest.Open(3)
        statements("a. %* b.").second shouldBe TextCheck.Rest.Open(3)
        statements("a.\nb & c.").second shouldBe TextCheck.Rest.Error(3, 5, "unexpected character '&'")
    }

    test("a text may begin with the value of an #external before it, and then its first statement may be one too") {
        statements("[false] #external e. [true] :- q.").first shouldBe listOf("[false] #external e. [true]", ":- q.")
        statements("[true] :~ p. [1@1] q.").first shouldBe listOf("[true] :~ p. [1@1]", "q.")
    }

    test("the offset of the last token, before a comment, an unterminated string or a rejected character") {
        TextCheck.statements("a. b(c) % d").lastToken shouldBe 6
        TextCheck.statements("a. b(\"c").lastToken shouldBe 4
        TextCheck.statements("a & b").lastToken shouldBe 0
        TextCheck.statements(" % x").lastToken shouldBe null
    }

    test("errors before grounding, whatever the schemas: unsafe variables, aggregates without comparison, navigation in heads") {
        errors("p(X) :- q(Y). r(N) :- not person(name: N). s(X) :- [e.p](X). t :- #count{ X : u(X) }.").map { it::class } shouldBe
            listOf(KaspError.UnsafeRule::class, KaspError.UnsafeRule::class, KaspError.GroundingError::class)
        errors("[e.p](X) :- q(X).").single().shouldBeInstanceOf<KaspError.MappingError>()
        errors("p(N, A) :- person(name: N, age: A), A > 1. q(X) :- [e.p.q](X, _).").shouldBeEmpty()
    }
})
