package io.kasp

import arrow.core.raise.either
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.core.spec.style.FunSpec
import io.kotest.datatest.withTests
import io.kotest.matchers.collections.shouldContainExactly
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

internal class SolverSpec : FunSpec({

    context("normal programs") {
        test("facts and stratified rules are decided by the grounder") {
            answers(
                """
                arc(a,b). arc(b,c). arc(c,d).
                reachable(X,Y) :- arc(X,Y).
                reachable(X,Y) :- arc(X,U), reachable(U,Y).
                #show reachable/2.
                """,
            ) shouldBe setOf(
                "reachable(a,b) reachable(a,c) reachable(a,d) reachable(b,c) reachable(b,d) reachable(c,d)",
            )
        }

        test("even negative loop has two answer sets") {
            answers("a :- not b. b :- not a.") shouldBe setOf("a", "b")
        }

        test("odd negative loop has none") {
            answers("a :- not a.") shouldBe emptySet()
        }

        test("positive loops are unfounded") {
            answers("p :- q. q :- p.") shouldBe setOf("")
            answers("p :- q. q :- p. p :- not r. r :- not p.") shouldBe setOf("p q", "r")
        }

        test("constraints filter answer sets") {
            answers("a :- not b. b :- not a. :- a.") shouldBe setOf("b")
        }

        test("stratified negation") {
            answers("p(1..3). q(2). r(X) :- p(X), not q(X).") shouldBe setOf("p(1) p(2) p(3) q(2) r(1) r(3)")
        }

        test("loop through a choice is still subject to foundedness") {
            answers(
                """
                {a}. b :- c. c :- b. c :- a.
                """,
            ) shouldBe setOf("", "a b c")
        }
    }

    context("disjunctive programs") {
        test("minimal models") {
            answers("a | b.") shouldBe setOf("a", "b")
            answers("a | b. a :- b.") shouldBe setOf("a")
        }

        test("head-cycle: both atoms by minimality") {
            answers("a | b. a :- b. b :- a.") shouldBe setOf("a b")
        }

        test("DLV-style 'v' disjunction") {
            answers("p v q :- not r. r v s.") shouldBe setOf("r", "p s", "q s")
        }

        test("non-head-cycle-free: classic minimality check") {
            // a|b, with a and b supporting each other through c: {a,b,c} is the only answer set.
            answers("a | b. c :- a. c :- b. a :- c. b :- c.") shouldBe setOf("a b c")
            // {a,b,d} satisfies the completion, but the loop {a,b} has no external support:
            // only the minimality check of the non-HCF component {a,b} rules it out.
            answers("c | d. a | b :- c. a :- b. b :- a.") shouldBe setOf("d", "a b c")
        }

        test("3-colourability of a triangle") {
            val program = """
                node(1..3). arc(1,2). arc(2,3). arc(1,3).
                col(X,red) | col(X,green) | col(X,blue) :- node(X).
                :- arc(X,Y), col(X,C), col(Y,C).
                #show col/2.
            """
            count(program) shouldBe 6
        }
    }

    context("choice rules and cardinality") {
        test("unbounded choice") {
            answers("{a; b}.") shouldBe setOf("", "a", "b", "a b")
        }

        test("bounded choice") {
            answers("1 {a; b; c} 1.") shouldBe setOf("a", "b", "c")
            answers("2 <= {a; b; c}.") shouldBe setOf("a b", "a c", "b c", "a b c")
        }

        test("choice with conditions") {
            count("item(1..4). 2 { pick(X) : item(X) } 2.") shouldBe 6
        }

        withTests(
            nameFn = { (n, expected) -> "$n-queens has $expected solutions" },
            4 to 2, 5 to 10, 6 to 4, 8 to 92,
        ) { (n, expected) ->
            val queens = """
                #const n = $n.
                row(1..n). col(1..n).
                1 { q(R,C) : col(C) } 1 :- row(R).
                :- q(R1,C), q(R2,C), R1 < R2.
                :- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C2 - C1.
                :- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C1 - C2.
            """
            count(queens) shouldBe expected
        }
    }

    context("aggregates") {
        test("#count in a constraint over a guess") {
            count("p(1..4). {in(X) : p(X)}. :- #count{X : in(X)} > 2.") shouldBe 1 + 4 + 6
        }

        test("#sum with weights") {
            answers(
                """
                w(a,3). w(b,4). w(c,5).
                {take(X) : w(X,_)}.
                :- #sum{W,X : take(X), w(X,W)} != 8.
                #show take/1.
                """,
            ) shouldBe setOf("take(a) take(c)")
        }

        test("#min and #max") {
            answers("v(3). v(7). v(5). lo(M) :- M = #min{X : v(X)}. hi(M) :- M = #max{X : v(X)}. #show lo/1. #show hi/1.") shouldBe
                setOf("hi(7) lo(3)")
            answers("{v(1..3)}. :- not #max{X : v(X)} = 2.") shouldBe setOf("v(2)", "v(1) v(2)")
            answers("{v(1..2)}. empty :- #min{X : v(X)} = #sup.") shouldBe setOf("empty", "v(1)", "v(2)", "v(1) v(2)")
        }

        test("assignment aggregate over non-deterministic atoms") {
            answers("{a; b}. n(N) :- N = #count{1 : a; 2 : b}. #show n/1.") shouldBe setOf("n(0)", "n(1)", "n(2)")
        }

        test("aggregate counts distinct tuples") {
            answers("p(1). p(2). q(1). c(N) :- N = #count{X : p(X); X : q(X)}. #show c/1.") shouldBe setOf("c(2)")
        }

        test("negative weights in #sum") {
            answers("{a; b}. :- #sum{3 : a; -2 : b} < 1.") shouldBe setOf("a", "a b")
        }

        test("recursion through convex aggregates follows clingo; through other aggregates it is rejected") {
            answers("p(1). p(X) :- #count{Y : p(Y)} = X.") shouldBe setOf("p(1)")
            // p(1) is certain, so != 1 is > 1 here: convex.
            answers("p(1). p(2) :- #count{Y : p(Y)} != 1.") shouldBe setOf("p(1)")
            either { Kasp.solve("p(1). { q }. p(2) :- #count{Y : p(Y); 3 : q} != 2.") }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.GroundingError>()
        }
    }

    context("optimisation") {
        test("weak constraints select optimal answer sets") {
            val program = """
                {a; b; c}.
                :- not a, not b, not c.
                :~ a. [3@1, a]
                :~ b. [2@1, b]
                :~ c. [2@1, c]
            """
            val result = kasp { Kasp.solve(program) }.toList()
            result.map { it.toString() }.toSet() shouldBe setOf("b", "c")
            result.forEach { it.cost shouldContainExactly listOf(Cost(1, 2)) }
        }

        test("violations with the same tuple are counted once (ASP-Core-2)") {
            val program = """
                {b; c}. :- not b, not c.
                :~ b. [2@1]
                :~ c. [2@1]
            """
            answers(program) shouldBe setOf("b", "c", "b c")
        }

        test("levels are lexicographic") {
            val program = """
                1 {x; y} 1.
                :~ x. [1@2]
                :~ y. [5@1]
            """
            answers(program) shouldBe setOf("y")
        }

        test("#maximize") {
            answers("{p(1..3)}. :- p(1), p(3). #maximize{X : p(X)}. #show p/1.") shouldBe setOf("p(2) p(3)")
        }

        test("improving mode ends with an optimum") {
            val program = "1 {a; b; c} 1. :~ a. [3] :~ b. [1] :~ c. [2]"
            val seen = kasp { Kasp.solve(program, SolveOptions(optimization = Optimization.IMPROVING)) }.toList()
            seen.last().toString() shouldBe "b"
            seen.zipWithNext().forEach { (a, b) -> (b.cost.single().value < a.cost.single().value) shouldBe true }
        }
    }

    context("language features") {
        test("classical negation") {
            answers("-p :- not p. q :- -p.") shouldBe setOf("-p q")
            answers("p. -p.") shouldBe emptySet()
        }

        test("anonymous variables under negation are projected") {
            answers("p(1,a). p(2,b). n(1..3). free(X) :- n(X), not p(X,_). #show free/1.") shouldBe setOf("free(3)")
        }

        test("intervals and arithmetic") {
            answers("n(1..5). sq(X, X*X) :- n(X), X \\ 2 = 1. #show sq/2.") shouldBe setOf("sq(1,1) sq(3,9) sq(5,25)")
        }

        test("constants can be overridden") {
            answers("#const k = 2. v(k).", SolveOptions(constants = mapOf("k" to io.kasp.syntax.Term.Num(7)))) shouldBe setOf("v(7)")
        }

        test("strings and comparisons") {
            answers("city(\"Rome\"). city(\"Oslo\"). first(X) :- city(X), not smaller(X). smaller(X) :- city(X), city(Y), Y < X. #show first/1.") shouldBe
                setOf("first(\"Oslo\")")
        }

        test("model limit") {
            kasp { Kasp.solve("{a;b;c}.", SolveOptions(models = 3)) }.count() shouldBe 3
        }

        test("unsafe rules are reported") {
            val error = either { Kasp.solve("p(X) :- not q(X).") }.shouldBeLeft()
            error.shouldBeInstanceOf<KaspError.UnsafeRule>().variables shouldBe setOf("X")
        }

        test("parse errors carry positions") {
            val error = either { Kasp.solve("p(X) :- q(X)\nr.") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()
            error.line shouldBe 2
        }
    }
})
