package io.kasp

import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.comparables.shouldBeLessThan
import io.kotest.matchers.shouldBe
import kotlin.time.Duration.Companion.seconds
import kotlin.time.measureTime

/**
 * Tests from the second review of issue #26 (head 96cfa06). Pruning the instances of a recursive
 * assignment (6cecce7) dropped an instance while its component was grounded, but not when the rule
 * was emitted at the end: `r(0) :- #min{3:not r(0)}<=0.`, whose aggregate cannot hold, made r(0)
 * possible only after the ground dependency graph was built, so the recursive #min/#max assignment
 * of the other rule that mentions r(0) was not encoded, and r(0) supported itself
 * (`{r(0)} :- #min{0:r(0)}=0.`). Expected answer sets are clingo 5.6.2's; main and the branch
 * with pruning turned off give them.
 */
internal class Review26bSpec : FunSpec({

    val prunedSum = "r(X) :- X = #sum{ A : r(A) }, #min{ 3 : not r(0) } <= X, X < 3."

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

    test("an instance dropped while its component is grounded is not emitted at the end either") {
        // Each of these gave an unfounded r(0) before the fix (all but the last four), with the
        // aggregate that cannot hold dropped while the component was grounded but emitted at the end.
        for ((program, expected) in listOf(
            // A choice head.
            "{ r(X) } :- X = #sum{ A : r(A) }, #min{ 3 : not r(0) } <= X, X < 3.\n{ r(X) } :- X = #min{ A : r(A) }, X < 3." to setOf(""),
            // The aggregate that cannot hold depends on X, or has a variable of its own.
            "r(X) :- X = #sum{ A : r(A) }, #min{ 3 : not r(X) } <= X, X < 3.\n{ r(X) } :- X = #min{ A : r(A) }, X < 3." to setOf(""),
            "d(0..1).\nr(X) :- X = #sum{ A : r(A) }, #min{ B+3 : d(B), not r(B) } <= X, X < 3.\n{ r(X) } :- X = #min{ A : r(A) }, X < 3." to
                setOf("d(0) d(1)"),
            // A #count assignment, a #sum that cannot be large enough, a #max assignment.
            "r(X) :- X = #count{ A : r(A) }, #sum{ 1 : not r(0) } > X+1, X < 3.\n{ r(X) } :- X = #max{ A : r(A) }, X >= 0, X < 3." to setOf(""),
            // #count and #sum assignments in the other rule, the aggregate negated, or not recursive.
            "$prunedSum\n{ r(X) } :- X = #count{ A : r(A) }, X < 3." to setOf(""),
            "$prunedSum\n{ r(X) } :- X = #sum{ A : r(A) }, X < 3." to setOf("", "r(0)"),
            "r(X) :- X = #sum{ A : r(A) }, not #min{ 3 : not r(0) } > X, X < 3.\n{ r(X) } :- X = #min{ A : r(A) }, X < 3." to setOf(""),
            "{ q }.\nr(X) :- X = #sum{ A : r(A) }, #min{ 3 : q } <= X, X < 3.\n{ r(X) } :- X = #min{ A : r(A) }, X < 3." to setOf("", "q"),
        )) withClue(program) { answers(program) shouldBe expected }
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
