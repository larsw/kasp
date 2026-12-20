package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeIn
import io.kotest.matchers.longs.shouldBeLessThan
import kotlin.time.measureTime

/** Second review of issue #29 (5191149): deciding which atoms are external, beyond its budget. */
internal class Review29bSpec : FunSpec({

    test("deciding which atoms are external takes about linear time on a chain of negated aggregates") {
        // The well-founded model of this win/move chain is found one position per round of the alternating
        // fixpoint in Bounds, and each round goes over all rules: 45 s for 8,000 positions, 1.2 s before the fix
        // of #29 (b44e224), which never judged an aggregate. The budget of the grounding for the external atoms
        // does not count this work.
        val n = 6_000
        val time = measureTime {
            kasp {
                Kasp.ground(
                    Kasp.parse(
                        "m(X,X+1) :- X = 0..${n - 1}. w(X) :- m(X,Y), not #count{1 : w(Y)} >= 1. " +
                            "{b}. a :- w(0), b. #external a. [true]",
                    ),
                )
            }
        }
        time.inWholeSeconds shouldBeLessThan 10L
    }

    test("a recursion that only a pruned instance starts, building nested terms, does not end the run") {
        // c never holds, so the solver's ground program has no t(...) (b44e224 answers in 0.5 s, keeping a's value).
        // The grounding for the external atoms keeps t(0,0) and builds t(f(f(...)),N) 20,000 deep, within its
        // budget; hashing such a term overflows the stack, and the StackOverflowError is not caught by its either,
        // so the run fails after about 12 s. clingo 5.6.2 grounds it (15 s) and gives { } and {b}: c's rule defines a.
        answers(
            "{b}. c :- 1 = #count{1:b; 2:b} > 1. t(0,0) :- c. t(f(X),N+1) :- t(X,N), N < 20000. " +
                "a :- t(f(f(0)),2). #external a. [true]",
        ) shouldBeIn listOf(setOf("a", "a b"), setOf("", "b"))
    }
})
