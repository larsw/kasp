package io.kasp

import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.syntax.parseProgram
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain

/** Cases found while reviewing issue #34. Expected answer sets were checked against clingo 5.6.2, with and without --eq=0. */
internal class Review34Spec : FunSpec({

    test("the message for an unsafe bound of a choice shows the bound") {
        fun message(rule: String) = either { Kasp.solve("#external p(X) : d(X). [free] d(1..2). $rule") }.shouldBeLeft().message
        message("{p(X) : d(X)} N :- p(1).").substringAfter("in rule: ") shouldContain "N"
        message("N {p(X) : d(X)} :- p(1).").substringAfter("in rule: ") shouldContain "N"
    }

    test("a choice whose bounds never hold does not define an external atom in its negative body") {
        // Right on main (549d5bb), where `not a` keeps the rule from defining `a`; gringo writes `:- not a.`
        answers("#external a. [true] 2 {a} :- not a.") shouldBe setOf("a")
        answers("#external a. [free] 2 {a} :- a, b. {b}.") shouldBe setOf("", "a", "b")
    }

    test("the bounds of each instance of a choice decide whether it defines an external atom") {
        answers("#external q(X) : d(X). [true] X {q(X)} :- d(X), q(X). d(0..2). #show q/1.") shouldBe emptySet()
        answers("#external q(X) : d(X). [free] X {q(X)} :- d(X), q(X). d(0..2). #show q/1.") shouldBe setOf("")
        // Without the instance for 2, whose constraint makes q(2) false, nothing defines q(2):
        answers("#external q(X) : d(X). [true] X {q(X)} :- d(X), q(X), X < 2. d(0..2). #show q/1.") shouldBe setOf("q(2)")
        // `{a} :- x` for the instance 0, `:- not a.` for the instance 2, whose ground body is the same:
        answers("#external a. [true] X {a} :- d(X), not a. d(0). d(2). #show a/0.") shouldBe emptySet()
        answers("#external a. [true] 1 {a} 0/0 :- a.") shouldBe setOf("a")
        answers("#external a. [true] 2 {a; b} 1 :- not a. {c}.") shouldBe setOf("a", "a c")
        answers("#external a. [true] {a; b; c} != 1 :- a.") shouldBe setOf("")
    }

    test("all the elements of a choice count for its bounds, also those of other components") {
        answers("#external a. [true] 2 {a; b : c} :- a. {c}.") shouldBe setOf("", "c")
        answers("#external a. [free] 3 {a; b : c} :- a, e. {c; e}.") shouldBe
            setOf("", "a", "c", "e", "a c", "c e")
        answers(
            "#external p(X) : d(X). [true] N {p(Y) : r(Y,M)} M :- p(1), N = #count{Z : d(Z)}, d(M). " +
                "r(1..2,1..3). d(1..2). #show p/1.",
        ) shouldBe setOf("")
    }

    test("a choice whose body has an aggregate that can never hold does not define an external atom in its body") {
        answers("#external a. [true] 1 {a} :- a, 2 <= #count{1 : b}. {b}.") shouldBe setOf("a", "a b")
        answers("#external a. [true] 1 {a} :- a, 1 <= #count{1 : b}. {b}.") shouldBe setOf("", "b")
    }

    test("the values of the external atoms are the same for parallel grounding") {
        val program =
            "#external p(X) : d(X). [true] d(1..60). {e(X)} :- d(X). " +
                "X-1 {p(X); p(Y) : e(Y), Y < 3} 9 :- d(X), p(X), d(Z), X+Z < 40. X {p(X)} :- d(X), not p(X)."
        fun ground(parallelism: GroundParallelism) = kasp { groundText(parseProgram(program), parallelism) }
        val expected = ground(GroundParallelism())
        for (threads in listOf(2, 4)) {
            ground(GroundParallelism(threads, minWork = 0, partWork = 1, adaptive = false)) shouldBe expected
        }
    }
})
