package io.kasp

import io.kasp.ground.GroundParallelism
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/** Review of issue #27: programs that main solves and the split of two-guard aggregates does not. */
internal class Review27Spec : FunSpec({

    test("an aggregate with two contradictory = guards is grounded no further than one that cannot hold") {
        // `X-1 = #sum{...} = X` never holds. Split into two aggregates that are not compared with each
        // other, its instances are kept, and each adds a q(X): "too many possible values for #sum".
        // Expected: clingo 5.6.2's answer sets.
        answers("q(X) :- X-1 = #sum{Y : q(Y); 2,1 : q(2)} = X, q(1). q(1). {q(2)}.")
            .mapTo(HashSet()) { a -> a.split(' ').sorted().joinToString(" ") } shouldBe setOf("q(1)", "q(1) q(2)")
    }

    test("instances whose two = guards have different values are not in the ground program") {
        // One value of X can equal T = 7; the split grounds 51 rules, each with the elements twice.
        val ground = kasp { groundText(parseProgram("{q(1..50)}. t(7). a(X) :- X = #count{Y : q(Y)} = T, t(T)."), GroundParallelism()) }
        ground.lines().count { it.startsWith("a(") } shouldBe 1
    }
})
