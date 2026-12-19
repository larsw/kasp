package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * Tests from the second review of the #25 fix (d4c22b5): an element `p : c` split from a choice rule
 * as `{p} :- B, c.` evaluated the aggregates of `B` once for each binding of `B` and `c` together,
 * where the choice rule evaluates them once for each binding of `B`.
 */
internal class Review25bSpec : FunSpec({

    /** The answer sets, or null if solving takes longer than [ms] (on a daemon thread: the grounder ignores interrupts). */
    fun within(ms: Long, text: String): Set<String>? {
        var result: Set<String>? = null
        val t = Thread { result = answers(text) }.apply { isDaemon = true; start() }
        t.join(ms)
        return result
    }

    test("the pruning budget of a recursive assignment is not spent once per binding of a choice element's condition") {
        // The element r(X) : w(Y) is split off as {r(X)} :- X = #count{..}, #min{..} = X, w(Y). The
        // #min was checked (pruned, #26) for every binding of w(Y) instead of once per X: 6,000 x
        // 3,002 elements exhausted PRUNING_BUDGET (10^7) in the first round, pruning stopped, every
        // count made r(count) possible and grounding did not end (not within 900 s). Main and
        // clingo 5.6.2 answer at once: the only answer set has the facts alone.
        val text = "{ r(X) : w(Y) } :- X = #count{ A : r(A) }, #min{ 0 : r(0); 5; B : big(B) } = X. w(1..6000). big(10..3010)."
        val found = within(60_000, text)
        (found != null) shouldBe true
        found!!.size shouldBe 1
        found.single().split(' ').none { it.startsWith("r(") } shouldBe true
    }

    test("an aggregate in the body of a choice element is grounded once per binding of its global variables") {
        // Not recursive, so not pruned: the #count was grounded (3,000 elements) for each of the
        // 120,000 bindings of X and Y, half a minute instead of a fraction of a second.
        val text = "{ p(X,Y) : w(Y) } :- d(X), #count{ Z : big(Z), Z > X } > 3. :- p(X,Y). d(1..20). w(1..6000). big(1..3000)."
        val found = within(20_000, text)
        (found != null) shouldBe true
        found!!.size shouldBe 1
        found.single().split(' ').none { it.startsWith("p(") } shouldBe true
    }
})
