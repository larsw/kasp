package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.comparables.shouldBeLessThan
import io.kotest.matchers.shouldBe
import kotlin.time.Duration.Companion.seconds
import kotlin.time.measureTime

/**
 * Failing tests from the second review of issue #26 (head 96cfa06). The first two: pruning the instances of a
 * recursive assignment (6cecce7) makes the recursive #min/#max assignment of the other rule lose its
 * encoding: `{r(0)} :- #min{0:r(0)}=0.` is emitted as is, so r(0) supports itself. Expected answer
 * sets are clingo 5.6.2's; main and the branch with pruning turned off give them.
 */
internal class Review26bSpec : FunSpec({

    test("pruning a recursive assignment keeps the other rule's recursive #min assignment founded") {
        val program = """
            r(X) :- X = #sum{ A : r(A) }, #min{ 3 : not r(0) } <= X, X < 3.
            { r(X) } :- X = #min{ A : r(A) }, X < 3.
        """.trimIndent()
        answers(program) shouldBe setOf("")
    }

    test("pruning a recursive assignment keeps the other rule's recursive #max assignment founded") {
        val program = """
            r(X) :- X = #sum{ A : r(A) }, #min{ 3 : not r(0) } <= X, X < 3.
            { r(X) } :- X = #max{ A : r(A) }, X < 3.
        """.trimIndent()
        answers(program) shouldBe setOf("", "r(#inf)")
    }

    test("two sums of the same variable are not joined as a cross product") {
        // LinearSolving gives each occurrence a fresh variable: d(V1), X = V1-1, d(V2), X = V2-2, so
        // the planner joins d with d and filters (quadratic: 50,000 facts take some 12 s, 100,000
        // some 50 s). Solved for the first occurrence only, as gringo does, it takes well under a
        // second: p(X) :- d(V), X = V-1, d(X+2).
        val program = "d(1..50000). p(X) :- d(X+1), d(X+2)."
        lateinit var ground: String
        measureTime { ground = kasp { Kasp.ground(program) } } shouldBeLessThan 5.seconds
        ground.lines().count { it.startsWith("p(") } shouldBe 49999
    }
})
