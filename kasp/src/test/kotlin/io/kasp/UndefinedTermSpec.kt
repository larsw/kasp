package io.kasp

import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.syntax.parseProgram
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

/**
 * Undefined arithmetic (issue #33): an undefined term drops the choice or aggregate element that it is
 * in, or, anywhere else, the whole instance of the rule. The expected answer sets and costs are those
 * of clingo 5.6.2; `OracleSpec` has random programs.
 */
internal class UndefinedTermSpec : FunSpec({

    /** Checks the answer sets, and that the ground program does not depend on the number of threads. */
    fun check(vararg cases: Pair<String, Set<String>>) = cases.forEach { (program, expected) ->
        withClue(program) {
            answers(program) shouldBe expected
            val ground = kasp { groundText(parseProgram(program), GroundParallelism()) }
            for (threads in listOf(2, 8)) {
                kasp { groundText(parseProgram(program), GroundParallelism(threads, minWork = 0, partWork = 1, adaptive = false)) } shouldBe ground
            }
        }
    }

    test("an undefined term in one atom of a disjunctive head drops the instance") {
        check(
            "d(1). a(X) | b(X/0) :- d(X)." to setOf("d(1)"),
            "d(1). a(X/0) | b(X) :- d(X)." to setOf("d(1)"),
            "c(1) | b(X-1) :- d(X). d(a)." to setOf("d(a)"),
            "a | b(1/0)." to setOf(""),
            "d(1). a(f(X/0)) | b :- d(X)." to setOf("d(1)"),
            "d(1). -a(X) | b(X/0) :- d(X)." to setOf("d(1)"),
            "d(1). a(X) | a(X/0) | a(2) :- d(X)." to setOf("d(1)"),
            "d(1). a(X/0) | b(X/0) :- d(X)." to setOf("d(1)"),
            "d(1..2). a(X) | b(2/(X-1)) :- d(X)." to setOf("a(2) d(1) d(2)", "b(2) d(1) d(2)"),
        )
    }

    test("so it does if the body is not certain, and in a recursive component") {
        check(
            "{d(1)}. a(X) | b(X/0) :- d(X)." to setOf("", "d(1)"),
            "{d(1)}. a(X) | b(X/X) :- X = #count{Y : d(Y)}." to setOf("", "a(1) d(1)", "b(1) d(1)"),
            "a(X) | b(2/X) :- a(X+1), X >= 0. a(2)." to setOf("a(1) a(2)", "a(2) b(2)"),
            // The aggregate is recursive: the instances are probed first, then emitted.
            "{c}. a(1) :- c. a(X) | b(1/(X-2)) :- d(X), #count{Y : a(Y)} >= 1. d(1..3)." to
                setOf("d(1) d(2) d(3)", "a(1) a(3) c d(1) d(2) d(3)", "a(1) b(1) c d(1) d(2) d(3)"),
        )
    }

    test("an undefined value of an interval or pool in a disjunctive head drops the rule of that value only") {
        check(
            "a(2/(0;1)) | c." to setOf("a(2)", "c"),
            "d(1). a(X) | b((X/0;5)) :- d(X)." to setOf("a(1) d(1)", "b(5) d(1)"),
            "d(0..2). a(2/(0..X)) | c :- d(X)." to setOf("a(1) a(2) d(0) d(1) d(2)", "c d(0) d(1) d(2)"),
            "d(1). a(X..2) | b(X/0) :- d(X)." to setOf("d(1)"),
            "d(1). a(1..X/0) | b(X) :- d(X)." to setOf("d(1)"),
        )
    }

    test("an undefined bound of a choice drops the instance, with its choice") {
        val chosen = setOf("d(1)", "a d(1)", "b d(1)", "a b d(1)")
        check(
            "d(1). X/0 {a; b} :- d(X)." to setOf("d(1)"),
            "d(1). {a; b} X/0 :- d(X)." to setOf("d(1)"),
            "d(1). {a; b} != 1/0 :- d(X)." to setOf("d(1)"),
            "d(1). 0 {a; b} X/0 :- d(X)." to setOf("d(1)"),
            "d(1). {a : c; b} X/0 :- d(X). c." to setOf("c d(1)"),
            "d(1). {a : not c; b} X/0 :- d(X). {c}." to setOf("d(1)", "c d(1)"),
            "d(1). {a; b} X+1 :- d(X)." to chosen,
            "{a; b} X+1 :- d(X-1). d(1)." to chosen,
            "{a; b} X+1 :- d(X). d(a)." to setOf("d(a)"),
            "d(1). {a(X)} X/(0;1) :- d(X)." to setOf("d(1)", "a(1) d(1)"),
            "2/X {a(1..2,X)} 2/X :- d(X). d(0..1)." to setOf("a(1,1) a(2,1) d(0) d(1)"),
        )
        // The elements of the choice are found late, one by one.
        check("{c}. e(1) :- c. {a(Y) : e(Y); e(2) : a(1)} 2/X :- d(X). d(0..1)." to setOf(
            "d(0) d(1)", "c d(0) d(1) e(1)", "a(1) c d(0) d(1) e(1)", "a(1) c d(0) d(1) e(1) e(2)",
        ))
    }

    test("an undefined term in an element of a choice drops that element only") {
        check(
            "d(1). {a(X); b(X/0)} :- d(X)." to setOf("d(1)", "a(1) d(1)"),
            "d(1). {a : d(X), X/0 = 1; b}." to setOf("d(1)", "b d(1)"),
            "d(1). {a(X) : not e(X/0); b} :- d(X)." to setOf("d(1)", "b d(1)"),
            "d(1). {a(X) : e(X/0); b} :- d(X)." to setOf("d(1)", "b d(1)"),
            "d(1). 1 {a(X/0) : d(X); b}." to setOf("b d(1)"),
            "d(1). 1 {a(X/0) : d(X)}." to emptySet(),
            "d(1). 1 {a(X/(0;1)); c} 1 :- d(X)." to setOf("a(1) d(1)", "c d(1)"),
        )
    }

    test("an undefined term in a body literal or a guard drops the instance; in an aggregate element, that element") {
        check(
            "d(1). a :- not d(X/0), d(X)." to setOf("d(1)"),
            "d(1). a :- X != X/0, d(X)." to setOf("d(1)"),
            "d(1). a :- not X/0 <= #count{ 1 : d(X) }, d(X)." to setOf("d(1)"),
            "d(1). a(N) :- N = #count{ 1 : d(X); X/0 : d(X); 2 : not d(X/0) }, d(X)." to setOf("a(1) d(1)"),
            "d(1). a(N) :- N = #sum{ 1 : d(X); X,X/0 }, d(X)." to setOf("a(1) d(1)"),
        )
    }

    test("an undefined term in a weak constraint, an element of #minimize or an #external declaration drops the instance") {
        fun costs(program: String) = kasp {
            Kasp.solve(program, SolveOptions(optimization = Optimization.IGNORE)).associate { a -> a.toString() to a.cost.sumOf { it.value } }
        }
        val free = mapOf("d(1)" to 0L, "c d(1)" to 0L)
        for (tail in listOf("X/0@1", "1@X/0", "1@1,X/0", "1/0@1")) costs("d(1). {c}. :~ c, d(X). [$tail]") shouldBe free
        costs("d(1). {c}. #minimize{ 1,X : c, d(X); X/0 : c, d(X); 2,X/0 : c, d(X) }.") shouldBe mapOf("d(1)" to 0L, "c d(1)" to 1L)
        check(
            "d(1). #external a(X/0) : d(X). [true]" to setOf("d(1)"),
            "d(1). #external a(X) : d(X), not b(X/0). [true]" to setOf("d(1)"),
            // An instance that is dropped does not define its head atoms.
            "d(1). #external a. [true] a | b(X/0) :- d(X)." to setOf("a d(1)"),
        )
    }

    test("an unbound variable in an arithmetic bound is reported once") {
        either { Kasp.solve("{a} X+1.") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>().variables shouldBe setOf("X")
    }
})
