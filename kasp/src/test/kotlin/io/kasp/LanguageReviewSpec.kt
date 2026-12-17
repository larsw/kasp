package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * Failing cases found while reviewing issue #16 (pools, |X|, #external, recursive aggregates).
 * Expected answer sets were checked against clingo 5.6.2 and 5.8.3.
 */
internal class LanguageReviewSpec : FunSpec({

    test("an external atom that a rule defines loses its external value, as in clingo") {
        // clingo: {} and {q(1) r}; kasp makes q(1) true (or a choice) anyway.
        answers("#external q(1). [true] q(1) :- r. {r}.") shouldBe setOf("", "q(1) r")
        answers("#external q(1). [free] q(1) :- r. {r}.") shouldBe setOf("", "q(1) r")
    }

    test("an absolute value may be a choice bound") {
        answers("1 { a ; b } |1-3|.") shouldBe setOf("a", "b", "a b")
        answers("|-1| { a ; b }.") shouldBe setOf("a", "b", "a b")
    }

    test("a recursive #count != 0 is monotone (it is #count >= 1) and accepted, as by clingo") {
        answers("r(1). r(2) :- #count{ X : r(X) } != 0.") shouldBe setOf("r(1) r(2)")
    }

    test("an aggregate that is recursive only at the level of predicates is accepted, as by clingo") {
        answers("{ p(1) }. p(2) :- #sum{ -1,X : p(X), X < 2 } >= -1.") shouldBe setOf("p(2)", "p(1) p(2)")
    }
})
