package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * Tests from the fourth review of the #25 fix (b641b7a): each element `p : c` with a positive
 * condition atom is split off as a rule `{p} :- B, c.` of its own, so the aggregates of `B` are
 * evaluated (and checked against PRUNING_BUDGET) once per element, where the choice rule evaluates
 * them once for all its elements.
 */
internal class Review25dSpec : FunSpec({

    /** The answer sets, or null if solving takes longer than [ms] or fails (on a daemon thread: the grounder ignores interrupts). */
    fun within(ms: Long, text: String): Set<String>? {
        var result: Set<String>? = null
        val t = Thread { result = runCatching { answers(text) }.getOrNull() }.apply { isDaemon = true; start() }
        t.join(ms)
        return result
    }

    test("the pruning budget of a recursive assignment is not spent once per element of a choice rule") {
        // Review25bSpec's program with 100 elements r(X) : wI(Y), each split off as
        // {r(X)} :- X = #count{..}, #min{..} = X, wI(Y). Each split rule checks the #min
        // (150,000 elements) for its own X: 100 times what the choice rule checks, so PRUNING_BUDGET
        // (10^7) runs out, pruning stops and r(X) grows until 'too many possible values for #count
        // assignment' (after 135 s). Main (6e244c7) answers in 1.8 s: the facts alone.
        val elements = (1..100).joinToString("; ") { "r(X) : w$it(Y)" }
        val facts = (1..100).joinToString(" ") { "w$it(1..10)." }
        val text = "{ $elements } :- X = #count{ A : r(A) }, #min{ 0 : r(0); 5; B : big(B) } = X. $facts big(10..150000)."
        val found = within(60_000, text)
        (found != null) shouldBe true
        found!!.size shouldBe 1
        found.single().split(' ').none { it.startsWith("r(") } shouldBe true
    }

    test("an aggregate in the body of a choice rule is evaluated once for all its elements in a round") {
        // With the fix, the choice rule itself is grounded in full, as before #25, and its elements are rules of
        // their own only for new atoms of their conditions. Here s(X) is derived one by one, so there
        // are 100 rounds, in each of which the #count (100,000 elements) is evaluated once for all 40
        // elements: 4 s, as on main; b641b7a evaluates it for each element (86 s).
        val elements = (0 until 40).joinToString("; ") { "t(X) : s(X), X > $it" }
        val text = "s(1). big(1..100000). { $elements } :- #count{ Z : big(Z) } >= 3, #count{ A : t(A), A < 3 } >= 0. " +
            "s(X+1) :- t(X), X < 100. :- not t(100)."
        val found = within(40_000, text)
        found?.size shouldBe 1
    }

    test("the aggregates of instances that only make atoms possible do not fill the memo") {
        // 1,500 atoms w(T) are derived in one round, and the plan for new atoms of the condition binds w(Y)
        // before n(X): 150,000 instances, all but those of X = 1 dropped after the #count of 2,000
        // choice atoms. The memo kept the ground aggregates, although nothing reads them while the
        // component is grounded (the other #count is recursive), was full after 8 of the 100, and the
        // others were evaluated 1,500 times: 35 s in b641b7a; main takes 2.3 s.
        val text = "n(1..100). {big(1,1..10); big(2..100,1..2000)}. w(0). t(1..1500). blocked(X) :- n(X), X > 1. " +
            "{ r(X,Y) : w(Y) } :- n(X), #count{ Z : big(X,Z) } >= 5, #count{ A : r(A,0), A < 3 } >= 0, not blocked(X). " +
            "w(T) :- t(T), r(_,0). :- big(_,_)."
        val found = within(20_000, text)
        found?.size shouldBe 1
    }

    test("elements that share the evaluations of the body aggregates have the right instances") {
        // The elements have other variables, in another order, than the body aggregates, one of which
        // assigns N, and all are instantiated for new atoms v(_) of their conditions. The answer sets
        // are clingo 5.6.2's (main, without the fix of #25, finds 32).
        val text = "d(1..3). {b(1..3)}. v(1). " +
            "{ p(X) : v(X); q(Y,N) : v(Y), Y <= X; v(Z+1) : p(Z), q(Z,M), Z < N } :- " +
            "d(X), N = #count{ B : b(B), B <= X }, #sum{ B : b(B), B != X } >= N. " +
            ":- b(1). :- d(X), q(X,1), p(X)."
        val found = answers(text).map { a -> a.split(' ').filter { it[0] in "bpqv" } }
        found.size shouldBe 44
        found.flatten().groupingBy { it }.eachCount() shouldBe mapOf(
            "b(2)" to 36, "b(3)" to 34, "p(1)" to 28, "p(2)" to 6, "q(1,0)" to 25, "q(1,1)" to 6, "q(1,2)" to 18,
            "q(2,1)" to 6, "q(2,2)" to 9, "v(1)" to 44, "v(2)" to 18,
        )
    }

    test("an atom of a choice rule with elements in several components does not support itself through an aggregate") {
        // q and p are in a component with the #count, s in a later one. Each element must be grounded with
        // the component of its own atom only: grounded again with that of s, where the #count is complete
        // and not encoded as recursive, {q(1)} could support itself (29 answer sets instead of 5).
        val text = "t(1..2). { p(3) }. { q(X); s(X); p(X) : t(X) } :- t(X), W = #count{ a,A : q(A); b,A : p(A); c }, W > 1."
        val found = answers(text).map { a -> a.split(' ').filter { it[0] in "pqs" } }
        found.size shouldBe 5
        found.flatten().none { it.startsWith("q(") } shouldBe true
    }
})
