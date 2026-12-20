package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.shouldBe
import kotlin.time.measureTime

/** Review of issue #29: programs that the base (b44e224) grounds, and the grounding for the external atoms does not. */
internal class Review29Spec : FunSpec({

    test("an assignment with too many values among the instances that are not for the solver is no error") {
        // The rule for c never holds, so the solver's ground program has no y(X) and the sum is 0. The grounding
        // that only decides which atoms are external keeps c and y(1..17): the sum then has 2^17 values, and
        // the error is raised, although no aggregate of the ground program has more than one. clingo 5.6.2's answer sets.
        answers(
            "{b}. c :- 1 = #count{1 : b; 2 : b} > 1. {y(1..17)} :- c. " +
                "s(S) :- S = #sum{2**X : y(X)}, S < 3. #external s(5). [true]",
        ) shouldBe setOf("s(0) s(5)", "b s(0) s(5)")
    }

    test("deciding which atoms are external takes about linear time when atoms are derived through aggregates one after the other") {
        // Each round of the fixpoint derives one active(X), and computes the sums of all other nodes again:
        // 40 s for 20,000 nodes, and 1.5 s without the external alarm (or before the fix).
        val n = 20_000
        val time = measureTime {
            kasp {
                Kasp.ground(
                    Kasp.parse(
                        "node(1..$n). edge(X,X+1,2) :- node(X), X < $n. {seed}. active(1) :- seed. " +
                            "active(X) :- node(X), #sum{W,Y : edge(Y,X,W), active(Y)} >= 2. " +
                            "alarm :- active($n). #external alarm. [true]",
                    ),
                )
            }
        }
        time.inWholeSeconds shouldBeLessThan 20L
    }
})
