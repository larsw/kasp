package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.parseTerm
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldStartWith
import io.kotest.matchers.types.shouldBeInstanceOf

/**
 * Language features beyond the core of ASP-Core-2 (issue #16). Expected answer sets were checked
 * against clingo 5.6.2.
 */
internal class LanguageSpec : FunSpec({

    fun parsed(text: String): String = kasp { Kasp.parse(text) }.toString()

    context("pools") {
        test("a pool in a fact or rule head stands for one rule per alternative") {
            parsed("p(1;2;3).") shouldBe "p(1).\np(2).\np(3)."
            parsed("p(X;Y) :- q(X,Y).") shouldBe "p(X) :- q(X,Y).\np(Y) :- q(X,Y)."
        }

        test("a pool separates whole argument vectors") {
            parsed("p(1,2;3).") shouldBe "p(1,2).\np(3)."
            parsed("p(a,(1,2;3)).") shouldBe "p(a,(1,2)).\np(a,3)."
            parsed("p((1;2)).") shouldBe "p(1).\np(2)."
        }

        test("pools in nested terms and arithmetic expand to every combination") {
            parsed("p(f(1;2),g(a;b)).") shouldBe "p(f(1),g(a)).\np(f(1),g(b)).\np(f(2),g(a)).\np(f(2),g(b))."
            answers("h(X) :- X = (1;2) + (10;20).") shouldBe setOf("h(11) h(12) h(21) h(22)")
        }

        test("a pool in a body literal stands for a disjunction of bodies, also under negation") {
            answers("r(2). b :- r(1;2).") shouldBe setOf("b r(2)")
            // As in gringo: `not q(1;2)` is `not q(1)` or `not q(2)`, one rule each.
            answers("q(1). a :- not q(1;2).") shouldBe setOf("a q(1)")
            answers("q(1). q(2). a :- not q(1;2).") shouldBe setOf("q(1) q(2)")
            answers("k :- 1 < (2;0).") shouldBe setOf("k")
        }

        test("a pool in a disjunctive head gives one disjunctive rule per alternative") {
            answers("x | p(5;6).") shouldBe setOf("x", "p(5) p(6)")
        }

        test("a pool in a choice element gives one element per alternative") {
            answers("1 { c(7;8) } 1.") shouldBe setOf("c(7)", "c(8)")
            answers("q(1). q(2). { c(X) : q(X;Y), q(X), Y = 2 }.").size shouldBe 4
        }

        test("a pool in an aggregate element gives one element per alternative") {
            answers("q(1). s(N) :- N = #sum{ (1;2) : q(1) }.") shouldBe setOf("q(1) s(3)")
            answers("q(1). q(3). c(N) :- N = #count{ X,Y : q(X), Y = (1;2) }.") shouldBe setOf("c(4) q(1) q(3)")
            answers("q(1). q(3). c(N) :- N = #count{ X : q(X;Y), q(X), Y = 3 }.") shouldBe setOf("c(2) q(1) q(3)")
        }

        test("a pool in a weak constraint gives one weak constraint per alternative, counted once per tuple") {
            costedAnswerList("q(1). q(3). :~ q(1;3). [1@1]", SolveOptions(models = 0)) shouldBe listOf("q(1) q(3)" to mapOf(1L to 1L))
        }

        test("an unpooled rule is checked for safety on its own") {
            either { Kasp.solve("q(1). p(X;Y) :- q(X).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
        }

        test("a pool is not a single term") {
            either { parseTerm("(1;2)") }.shouldBeLeft().message shouldStartWith "parse error at 1:3: "
        }

        test("constants are substituted before unpooling") {
            parsed("#const n = 3. p(1;n).") shouldBe "p(1).\np(3)."
        }
    }
})
