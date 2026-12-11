package io.kasp

import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.datatest.withTests
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain

/** A program and its expected answer sets, each a sorted, space-separated string. */
private data class Case(val name: String, val program: String, val expected: Set<String>)

/**
 * Grounder features that the examples in [SolverSpec] do not reach: patterns with function
 * terms, assignments and intervals, aggregate assignments over guessed atoms, aggregate guards
 * at #inf and #sup, undefined arithmetic, and constants inside terms, aggregates and weak constraints.
 */
internal class GroundingSpec : FunSpec({

    withTests(
        nameFn = { it.name },
        listOf(
            Case(
                "function terms in body atoms are matched against ground terms",
                "p(f(1)). p(f(2)). p(g(3)). q(X) :- p(f(X)). #show q/1.",
                setOf("q(1) q(2)"),
            ),
            Case(
                "arithmetic inside a function term is evaluated before matching",
                "r(2). p(f(g(1),2)). p(h(-1)). s(Y) :- r(Y), p(f(g(Y-1),Y)). v(X) :- r(X), p(h(-(X-1))). #show s/1. #show v/1.",
                setOf("s(2) v(2)"),
            ),
            Case(
                "assignments bind a variable on either side, also to every value of an interval",
                "q(X) :- X = 1..3. r(X,Y) :- Y = X+1, X = 1..2. s(X) :- 2*3 = X. #show q/1. #show r/2. #show s/1.",
                setOf("q(1) q(2) q(3) r(1,2) r(2,3) s(6)"),
            ),
            Case(
                "a comparison with an interval holds if one of its values satisfies it",
                "in :- 2 = 1..3. out :- 5 = 1..3.",
                setOf("in"),
            ),
            Case(
                "intervals inside function terms, under unary minus and in arithmetic expand",
                "p(f(1..2)). n(-(1..2)). m((1..2)*10).",
                setOf("m(10) m(20) n(-1) n(-2) p(f(1)) p(f(2))"),
            ),
            Case(
                "every comparison operator in rule bodies",
                """
                n(1..3).
                eq(X) :- n(X), X = 2.  ne(X) :- n(X), X != 2.
                lt(X) :- n(X), X < 2.  le(X) :- n(X), X <= 2.
                gt(X) :- n(X), X > 2.  ge(X) :- n(X), X >= 2.
                #show eq/1. #show ne/1. #show lt/1. #show le/1. #show gt/1. #show ge/1.
                """,
                setOf("eq(2) ge(2) ge(3) gt(3) le(1) le(2) lt(1) ne(1) ne(3)"),
            ),
            Case(
                "#sum assignment over guessed atoms takes every reachable value",
                "{a(1); a(2)}. s(N) :- N = #sum{X : a(X)}. #show s/1.",
                setOf("s(0)", "s(1)", "s(2)", "s(3)"),
            ),
            Case(
                "#min assignment over guessed atoms is #sup for the empty set",
                "{a(1); a(5)}. m(N) :- N = #min{X : a(X)}. #show m/1.",
                setOf("m(#sup)", "m(1)", "m(5)"),
            ),
            Case(
                "#max assignment over guessed atoms is #inf for the empty set",
                "{a(1); a(5)}. m(N) :- N = #max{X : a(X)}. #show m/1.",
                setOf("m(#inf)", "m(1)", "m(5)"),
            ),
            Case(
                "a literal and its negation in the same #sum",
                "{a}. one :- #sum{1,x : a; 2,y : not a} >= 1. two :- #sum{1,x : a; 2,y : not a} >= 2. #show one/0. #show two/0.",
                setOf("one", "one two"),
            ),
            Case(
                "a disjunction whose heads ground to the same atom is a normal rule",
                "p(1). a(X) | a(Y) :- p(X), p(Y).",
                setOf("a(1) p(1)"),
            ),
            Case(
                "arithmetic in a body atom is evaluated with the variables bound before it",
                "p(1..3). r(2..4). n(-1). q(X) :- p(X), r(X+1). m(X) :- p(X), n(-X). #show q/1. #show m/1.",
                setOf("m(1) q(1) q(2) q(3)"),
            ),
            Case(
                "local variables inside function terms are projected away",
                "{p(f(1),2); p(f(3),4)}. any :- p(f(X),Y). #show any/0.",
                setOf("", "any"),
            ),
            Case(
                "anonymous variables in a negated atom are projected, also inside function terms and arithmetic",
                "q(1..2). p(0, f(1, a), 2, -1). h(X) :- q(X), not p(_, f(X, _), X+1, -X). #show h/1.",
                setOf("h(2)"),
            ),
            Case(
                "#count and #sum are integers, so they are below every constant",
                "p(1). {q(1)}. low :- #count{X : p(X)} < foo. high :- #sum{X : q(X)} > foo. #show low/0. #show high/0.",
                setOf("low"),
            ),
            Case(
                "division by zero drops the rule instance, assignment, aggregate element or weak constraint",
                """
                p(1..2).
                q(X) :- p(X), X/0 > 1.  r(X) :- p(X), Y = X/0.  h(X/0) :- p(X).  w(X) :- p(X), X \ 0 = 0.
                s(N) :- N = #sum{X/0 : p(X); 5 : p(1)}.  c(N) :- N = #count{X : p(X), X/0 = 1}.
                :~ p(X). [X/0@1, X]
                :~ p(X). [1@X/0, X]
                :~ p(X). [1@1, f(X/0)]
                """,
                setOf("c(0) p(1) p(2) s(5)"),
            ),
        ),
    ) { (_, program, expected) ->
        withClue(program) { answers(program) shouldBe expected }
    }

    test("#min and #max compared with #inf and #sup") {
        // #inf < every integer < #sup; the empty set has value #sup for #min and #inf for #max.
        val bounds = mapOf("#inf" to Double.NEGATIVE_INFINITY, "#sup" to Double.POSITIVE_INFINITY)
        for (fn in listOf("#min", "#max")) for (op in CmpOp.entries) for ((bound, b) in bounds) {
            val emptyValue = if (fn == "#min") Double.POSITIVE_INFINITY else Double.NEGATIVE_INFINITY
            fun holds(value: Double) = op.holds(value.compareTo(b))
            val expected = setOf(if (holds(emptyValue)) "t" else "", if (holds(1.0)) "a(1) t" else "a(1)")
            val program = "{a(1)}. t :- $fn{X : a(X)} ${op.symbol} $bound."
            withClue(program) { answers(program) shouldBe expected }
        }
    }

    test("left guards and negated aggregates") {
        val subsets = listOf(emptyList(), listOf(1), listOf(2), listOf(1, 2))
        for (op in CmpOp.entries) for (negated in listOf(false, true)) {
            val program = "{a(1); a(2)}. t :- ${if (negated) "not " else ""}1 ${op.symbol} #count{X : a(X)}."
            val expected = subsets.map { s ->
                val t = op.holds(1.compareTo(s.size)) != negated
                (s.map { "a($it)" } + listOfNotNull("t".takeIf { t })).joinToString(" ")
            }.toSet()
            withClue(program) { answers(program) shouldBe expected }
        }
    }

    test("constants are substituted inside function terms, aggregates, weak constraints and #show") {
        val program = """
            #const k = 1.
            n(1..3). {a(X) : n(X)}. c(f(k), -k).
            :- #count{X : a(X)} > k.
            :~ n(X), not a(X). [k@1, X]
            #show a/1. #show c/2.
        """
        val all = SolveOptions(models = 0)
        answers(program, all) shouldBe setOf("a(1) c(f(1),-1)", "a(2) c(f(1),-1)", "a(3) c(f(1),-1)")
        answers(program, all.copy(constants = mapOf("k" to Term.Num(2)))) shouldBe
            setOf("a(1) a(2) c(f(2),-2)", "a(1) a(3) c(f(2),-2)", "a(2) a(3) c(f(2),-2)")
    }

    test("the ground program lists weak constraints with their weight, level and terms") {
        kasp { Kasp.ground("{a(1)}. :~ a(X). [X@2, X, foo]") } shouldContain ":~ a(1). [1@2,1,foo]"
    }
})
