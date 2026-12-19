package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/** Failing tests from the second review of the #25 fix (d4c22b5): not fixed here. */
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
        // #min is checked (pruned, #26) for every binding of w(Y) instead of once per X: 6,000 x
        // 3,002 elements exhaust PRUNING_BUDGET (10^7) in the first round, pruning stops, every
        // count makes r(count) possible and grounding does not end (not within 900 s). Main and
        // clingo 5.6.2 answer at once: the only answer set has the facts alone.
        val text = "{ r(X) : w(Y) } :- X = #count{ A : r(A) }, #min{ 0 : r(0); 5; B : big(B) } = X. w(1..6000). big(10..3010)."
        val found = within(60_000, text)
        (found != null) shouldBe true
        found!!.size shouldBe 1
        found.single().split(' ').none { it.startsWith("r(") } shouldBe true
    }
})
