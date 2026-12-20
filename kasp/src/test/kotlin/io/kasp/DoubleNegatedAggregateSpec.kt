package io.kasp

import arrow.core.raise.either
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * `not not #agg{...}`, found in the review of issue #28. The parser reads the second `not` as a
 * constant, the left guard `not <= #agg{...}`. No integer is at least a constant, so for #count and
 * #sum the literal always holds. For #min and #max the comparison with a constant was an error
 * until #28, and now gives wrong answer sets as well.
 */
internal class DoubleNegatedAggregateSpec : FunSpec({

    test("a doubly negated aggregate has clingo's answer sets or is rejected, but is not taken for another literal") {
        for (aggregate in listOf("#max{ 1 : b }", "#min{ -1 : b; 2 }", "#count{ 1 : b }", "#sum{ 1 : b }")) {
            val op = if (aggregate.startsWith("#min")) "< 0" else ">= 1"
            val text = "{b}. a :- not not $aggregate $op."
            // clingo 5.6.2: a holds iff b does.
            withClue(text) { either { Kasp.solve(text).map { it.toString() }.toSet() }.fold({ null }, { it }).let { it == null || it == setOf("", "a b") } shouldBe true }
        }
    }
})
