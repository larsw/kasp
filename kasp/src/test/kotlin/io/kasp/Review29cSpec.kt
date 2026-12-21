package io.kasp

import com.sun.management.ThreadMXBean
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.string.shouldContain
import java.lang.management.ManagementFactory
import kotlin.time.measureTime

/** Regressions in the third review of #29 (abd831b). */
internal class Review29cSpec : FunSpec({

    test("an unrelated aggregate does not remove a false external from its predicate's domain") {
        val program = "#external f. q :- f. {b}. #external a. [true]"
        kasp { Kasp.ground(program) } shouldContain "q :- f."
        kasp { Kasp.ground("$program a :- #count{1:b} > 5.") } shouldContain "q :- f."
    }

    // Measure cumulative allocations on the grounding thread, so the examples can stay well below
    // the size at which the VM runs out of memory. No parallel grounding in Kasp.ground.
    fun allocatedMiB(program: String): Long {
        val bean = ManagementFactory.getPlatformMXBean(ThreadMXBean::class.java)
        val before = bean.currentThreadAllocatedBytes
        kasp { Kasp.ground(program) }
        return (bean.currentThreadAllocatedBytes - before) shr 20
    }

    test("one disjunction does not need an edge for every ordered pair of head atoms") {
        // At 6,000 atoms this runs out of a 1 GiB heap, without a single aggregate.
        val head = (0 until 2_000).joinToString(" | ") { "p($it)" }
        allocatedMiB("$head. #external p(0). [true]") shouldBeLessThan 128L
    }

    test("unrelated facts do not need copies of the whole atom table for each fact") {
        allocatedMiB("d(1..50000). #external a. [true]") shouldBeLessThan 512L
    }

    test("one back edge on the negated aggregate chain does not cause full rescans each round") {
        // w(n-1) already follows from the absence of w(n). The redundant rule closes the cycle.
        val n = 2_000
        allocatedMiB(
            "m(X,X+1) :- X = 0..${n - 1}. w(X) :- m(X,Y), not #count{1 : w(Y)} >= 1. " +
                "w(${n - 1}) :- w(0). {b}. a :- w(0), b. #external a. [true]",
        ) shouldBeLessThan 512L
    }

    val seed = "{b}. c :- 1 = #count{1:b; 2:b} > 1. #external a. [true]"

    test("a choice conditioned on a pruned instance checks the budget before expanding its interval") {
        // The rule has no body, but the choice element has a condition. At 10,000,000 this exhausts 1 GiB.
        allocatedMiB("$seed {p(1..500001) : c}. a :- p(2).") shouldBeLessThan 128L
    }

    test("the term limit also bounds work on repeated subterms below the depth limit") {
        val time = measureTime {
            kasp { Kasp.ground("$seed t(0,0) :- c. t(f(X,X),N+1) :- t(X,N), N < 27. a :- t(f(0,0),1).") }
        }
        time.inWholeSeconds shouldBeLessThan 5L
    }
})