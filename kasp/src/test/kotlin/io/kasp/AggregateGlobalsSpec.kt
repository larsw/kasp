package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.parseProgram
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.checkAll
import kotlin.random.Random

/**
 * Aggregates compared with a global variable (issue #26). A variable of the guard that also occurs
 * in the elements is global there: each of its values has the elements of its own, and it is
 * bound by another literal (gringo calls the rule unsafe otherwise). kasp took `X = #count{...}`
 * for an assignment of X whatever the elements, grounded them with X free and so gave each value
 * of X the elements of all of them.
 */
internal class AggregateGlobalsSpec : FunSpec({

    /** The answer sets with their atoms sorted by name, as [GlobalsProgram.oracle] gives them. */
    fun sortedAnswers(text: String): Set<String> = answers(text).mapTo(HashSet(), ::sortAtoms)

    test("an aggregate compared with a global variable has the elements of that variable's value only (issue #26)") {
        // Expected answer sets: clingo 5.6.2's (answer sets separated by |).
        val programs = mapOf(
            // As reported: = with the guard on either side, and the recursive #sum.
            "p(X) :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            "p(X) :- dom(X), #count{a : q(X); b : q(X)} = X. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            "q(X) :- dom(X), r, #sum{Y:q(Y); 1,k:q(X)} = X. dom(1..2). q(1). {r}." to "dom(1) dom(2) q(1)|dom(1) dom(2) q(1) r",
            // Negated, and other comparisons.
            "p(X) :- dom(X), not X = #count{a : q(X); b : q(X)}. q(1). dom(1..2)." to "dom(1) dom(2) p(1) p(2) q(1)",
            "p(X) :- dom(X), not #count{a : q(X); b : q(X)} = X. q(1). dom(1..2)." to "dom(1) dom(2) p(1) p(2) q(1)",
            "s(X) :- dom(X), not #count{a : q(X); b : q(X)} != X. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            "p(X) :- dom(X), X != #count{a : q(X); b : q(X)}. q(1). dom(1..3)." to "dom(1) dom(2) dom(3) p(1) p(2) p(3) q(1)",
            "p(X) :- dom(X), X < #count{a : q(X); b : q(X); c : q(Y), Y < X}. q(1). dom(1..3)." to "dom(1) dom(2) dom(3) p(1) q(1)",
            "p(X) :- dom(X), #count{a : q(X); b : q(X); c : q(Y), Y < X} >= X. q(1). q(2). dom(1..3)." to
                "dom(1) dom(2) dom(3) p(1) p(2) q(1) q(2)",
            // The variable in the lower or the upper bound of a range, or in both.
            "p(X) :- dom(X), X-1 <= #count{a : q(X); b : q(X); Y : q(Y), Y < X} <= X. q(1). q(2). dom(1..3)." to
                "dom(1) dom(2) dom(3) p(3) q(1) q(2)",
            "p(X) :- dom(X), 0 <= #count{a : q(X); b : q(X); Y : q(Y), Y < X} <= X-1. q(1). q(2). dom(1..3)." to
                "dom(1) dom(2) dom(3) p(3) q(1) q(2)",
            "p(X) :- dom(X), X = #count{a : q(X); b : q(X)} = X. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            "p(X) :- dom(X), 1 = #count{a : q(X); b : q(X)} = X. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            // #sum, #min and #max, the variable in a tuple too.
            "p(X) :- dom(X), X = #sum{X : q(X); 1,a : q(X)}. q(1). q(2). dom(1..3)." to "dom(1) dom(2) dom(3) q(1) q(2)",
            "p(X) :- dom(X), X = #sum{X : q(X); -1,a : q(X); 2,b : q(X)}. q(1). q(2). dom(1..3)." to "dom(1) dom(2) dom(3) q(1) q(2)",
            "p(X) :- dom(X), X = #min{Y : q(Y), Y >= X; 9 : q(X)}. q(1). q(3). dom(1..3)." to "dom(1) dom(2) dom(3) p(1) p(3) q(1) q(3)",
            "p(X) :- dom(X), X = #max{Y : q(Y), Y <= X; 0 : q(X)}. q(1). q(3). dom(1..3)." to "dom(1) dom(2) dom(3) p(1) p(3) q(1) q(3)",
            "p(X) :- dom(X), #max{Y : q(Y), Y < X} = X - 1. q(1). q(2). dom(1..3)." to "dom(1) dom(2) dom(3) p(2) p(3) q(1) q(2)",
            // Choice rules, constraints, a disjunctive head.
            "{p(X)} :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). q(2). dom(1..2)." to "dom(1) dom(2) p(2) q(1) q(2)|dom(1) dom(2) q(1) q(2)",
            "{p(X) : dom(X)} :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). q(2). dom(1..2)." to
                "dom(1) dom(2) p(2) q(1) q(2)|dom(1) dom(2) q(1) q(2)",
            ":- dom(X), X = #count{a : q(X); b : q(X)}. {q(1)}. {q(2)}. dom(1..2)." to "dom(1) dom(2)|dom(1) dom(2) q(1)",
            ":- dom(X), #count{a : q(X); b : q(X)} != X, X < 2. {q(1)}. {q(2)}. dom(1..2)." to "",
            "p | t :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). dom(1..2)." to "dom(1) dom(2) q(1)",
            "{q(X)} :- dom(X). p(X) :- dom(X), X = #count{a : q(X); b : q(X); c: q(Y), Y > X}. dom(1..3)." to
                "dom(1) dom(2) dom(3)|dom(1) dom(2) dom(3) p(1) p(2) q(2)|dom(1) dom(2) dom(3) p(1) q(2) q(3)|" +
                "dom(1) dom(2) dom(3) p(1) q(3)|dom(1) dom(2) dom(3) p(2) q(1) q(2)|dom(1) dom(2) dom(3) q(1)|" +
                "dom(1) dom(2) dom(3) q(1) q(2) q(3)|dom(1) dom(2) dom(3) q(1) q(3)",
            // Bound by an atom that is not a fact, by negative conditions, two aggregates, and an assignment beside.
            "p(X) :- q(X), X = #count{a : q(X); b : r(X)}. q(1). q(2). {r(1)}. {r(2)}." to
                "p(1) p(2) q(1) q(2) r(2)|p(1) q(1) q(2)|p(2) q(1) q(2) r(1) r(2)|q(1) q(2) r(1)",
            "p(X) :- dom(X), X = #count{a : not q(X); b : not q(X)}. q(1). dom(0..2)." to "dom(0) dom(1) dom(2) p(2) q(1)",
            "p(X) :- dom(X), X = #count{a : q(X); b : r(X)}, X = #count{c : r(X); d : q(X)}. q(1). r(1). dom(1..2)." to
                "dom(1) dom(2) q(1) r(1)",
            "p(X,N) :- dom(X), N = #count{a : q(X); b : q(X)}. q(1). dom(1..2)." to "dom(1) dom(2) p(1,2) p(2,0) q(1)",
            // Recursive: the aggregate is over the rule's own head.
            "q(X) :- dom(X), X = #count{a : q(X); b : q(Y), Y < X}. dom(1..3). q(1)." to "dom(1) dom(2) dom(3) q(1)",
            "q(X) :- dom(X), #count{a : q(X); b : q(Y), Y < X} >= 1. dom(1..3). q(1)." to "dom(1) dom(2) dom(3) q(1) q(2) q(3)",
            "q(X) :- dom(X), X = #count{Y : q(Y), Y < X; b : q(X)}. dom(1..4). q(1)." to "dom(1) dom(2) dom(3) dom(4) q(1)",
            "q(X) :- dom(X), #sum{1,Y : q(Y), Y < X} = X - 1. dom(1..4). q(1)." to "dom(1) dom(2) dom(3) dom(4) q(1) q(2) q(3) q(4)",
            "q(X) :- dom(X), r, #sum{Y:q(Y); 1,k:q(X)} >= X. dom(1..2). q(1). {r}." to "dom(1) dom(2) q(1)|dom(1) dom(2) q(1) r",
            "q(X) :- dom(X), r, #sum{Y:q(Y); 1,k:q(X)} <= X. dom(1..2). q(1). {r}." to "dom(1) dom(2) q(1)",
            "q(X) :- dom(X), r, X <= #sum{Y:q(Y); 1,k:q(X)} <= X+1. dom(1..2). q(1). {r}." to "dom(1) dom(2) q(1)|dom(1) dom(2) q(1) r",
            "q(X) :- q(Y), X = Y+1, X < 4, #count{a : q(X); b: q(Y)} = 1. q(1)." to "",
            "a(X) :- dom(X), #count{a : b(X); b : b(X)} = X. b(X) :- dom(X), not a(X). dom(1..2)." to "",
        )
        for ((text, expected) in programs) withClue(text) {
            val sets = if (expected.isEmpty()) emptySet() else expected.split('|').toSet()
            sortedAnswers(text) shouldBe sets
        }
    }

    test("a recursive #count assignment beside an aggregate compared with its variable terminates (found reviewing #26)") {
        // X occurs in the #min's elements, so since the #26 fix the recursive #count assigns X and
        // the #min is a comparison. While the component was grounded kasp left the comparison out,
        // so it was possibly true for every X: r(X) became possible for each count, which raised
        // the count, and grounding never ended. Now an instance whose #min cannot be X with the
        // elements found so far (gringo sees that #min{0 : r(0); X+1} = X fails for X >= 1) is
        // dropped. Main assigned X from the #min and answered. The second program has no #26 shape
        // and did not terminate on main either. Expected: clingo 5.6.2's (one empty answer set each).
        // Solved on a daemon thread: the grounder does not stop when interrupted.
        fun within20s(text: String): Set<String>? {
            var result: Set<String>? = null
            val t = Thread { result = sortedAnswers(text) }.apply { isDaemon = true; start() }
            t.join(20_000)
            return result
        }
        within20s("{ r(X) } :- X = #min{ 0 : r(0); X+1 }, X = #count{ A : r(A) }.") shouldBe setOf("")
        within20s("{ r(X) } :- X = #count{ A : r(A) }, #min{ 0 : r(0); 5 } = X.") shouldBe setOf("")
    }

    test("while a recursive assignment is grounded, an instance whose other recursive aggregate cannot hold is dropped") {
        // Expected: clingo 5.6.2's. Each program grounds for ever (or stops at the #sum cap) on the
        // #26 branch before this was done, and the second is rejected there and on main as recursion
        // through !=: the instances that made the aggregate recursive were never possible.
        fun within20s(text: String): Set<String>? {
            var result: Set<String>? = null
            val t = Thread { result = sortedAnswers(text) }.apply { isDaemon = true; start() }
            t.join(20_000)
            return result
        }
        within20s("{ r(X) } :- X = #count{ A : r(A) }, X <= #max{ 2 : r(1); 1 }.") shouldBe setOf("")
        within20s("{ r(X) } :- d(X), X = #count{ A : r(A) }, #sum{ A : r(A); 1,b : r(X) } != X. d(0..4).") shouldBe
            setOf("d(0) d(1) d(2) d(3) d(4)")
        // Y occurs in the #max's elements, so the #sum assigns it. Each subset of r(1..8) is an answer
        // set: none of them makes the #max equal to its sum. Before, every sum made r(Y) possible, and
        // the sums of these grew past the cap on the values of a #sum assignment.
        val subsets = within20s("{r(Y)} :- #max{A : e(A,Y), not r(A)} = Y, #sum{A : r(A)} = Y. {r(1..8)}. e(1..3,1..3).")
        subsets?.size shouldBe 256
        subsets.orEmpty().all { set -> set.split(' ').none { it.startsWith("r(") && it.removePrefix("r(").removeSuffix(")").toInt() > 8 } } shouldBe true
        // A comparison that is not recursive drops them too: kasp kept #count{ X : r(B) } >= X-1 as
        // possibly true for every X (decide keeps an aggregate unless its elements are all certain),
        // so the #count assigning X grew without end. Main does not stop on it either.
        within20s(
            "{ q(X) } :- #count{ 3 : q(B), B < X } = X, #min{ B+1 : r(B); A+1 : r(A); 2 : q(A) } = X-1. " +
                "{ q(X) } :- #count{ X : r(B) } >= X-1, X = #count{ A : r(A); 3 : q(A); A : q(A) }. { r(1..2) }.",
        ) shouldBe setOf("", "r(1)", "r(1) r(2)", "r(2)")
        // Comparisons that are not recursive, and negated ones, are as before.
        sortedAnswers("q(X) :- X = #sum{ A : r(A) }, #max{ A : q(A); 0 } < 3. {r(1..3)}.") shouldBe
            setOf("q(0)", "q(1) r(1)", "q(2) r(2)")
        sortedAnswers("{ r(X) } :- d(X), X = #count{ A : r(A) }, #min{ A : r(A); 3 } >= X. d(0..5).") shouldBe setOf("d(0) d(1) d(2) d(3) d(4) d(5)")
    }

    test("a recursive #count, #min or #max assignment whose values grow without end stops at a cap, as one of #sum does") {
        // r(X) adds a value to the aggregate that assigns X, in every round: gringo (clingo 5.6.2) does
        // not stop. kasp stops at 10,000 values. Solved on a daemon thread with a time limit.
        fun error(text: String): KaspError? {
            var result: KaspError? = null
            val t = Thread { result = either { Kasp.solve(text).toList() }.leftOrNull() }.apply { isDaemon = true; start() }
            t.join(120_000)
            return result
        }
        for ((text, function) in listOf(
            "{ r(X) } :- X = #count{ A : r(A) }." to "#count",
            "{ r(X) } :- X = #max{ A+1 : r(A); 0 }." to "#max",
        )) withClue(text) {
            error(text).shouldBeInstanceOf<KaspError.GroundingError>().detail shouldBe "too many possible values for $function assignment"
        }
    }

    test("#min and #max take non-integer weights such as #inf, #sup and constants into account (issue #28, found reviewing #26)") {
        // gringo orders all terms (#inf < integers < constants < ... < #sup) and #min/#max range over
        // them; kasp dropped non-integer weights. Reached in practice by X = #max{...} over an empty
        // set (X = #inf) feeding another aggregate's elements. Expected: clingo 5.6.2's.
        sortedAnswers("q(#inf). p :- #min{ 7; A : q(A) } < 0.") shouldBe setOf("p q(#inf)")
        sortedAnswers("q(#inf). p(M) :- M = #min{ 7; A : q(A) }.") shouldBe setOf("p(#inf) q(#inf)")
        sortedAnswers("q(a). p(M) :- M = #max{ 7; A : q(A) }.") shouldBe setOf("p(a) q(a)")
        // Recursive, from the random comparison: no answer set (q(#inf) would make the #min #inf).
        sortedAnswers("q(X) :- X = #max{ A : r(A) }, X < #min{ 7; A : q(A) }.") shouldBe emptySet()
    }

    test("a variable assigned by one guard and used in the other guard of the same aggregate (issue #27)") {
        // X = #agg{...} < t(X): gringo assigns X from the = guard and then checks the other guard
        // with that value. kasp evaluated the other guard before X had a value, so `< X+1` was
        // undefined and gave nothing, and it ignored a guard `< X` or `!= X` altogether, so that gave
        // p(1). Expected: clingo 5.6.2's.
        sortedAnswers("p(X) :- X = #count{ a } < X+1.") shouldBe setOf("p(1)")
        sortedAnswers("p(X) :- d(X), X = #max{ 1 } < X. d(0..2).") shouldBe setOf("d(0) d(1) d(2)")
        sortedAnswers("p(X) :- d(X), X = #max{ 1 } < X+1. d(0..2).") shouldBe setOf("d(0) d(1) d(2) p(1)")
        sortedAnswers("p(X) :- d(X), X = #max{ 1 : q } < X+1. d(0..2). {q}.") shouldBe setOf("d(0) d(1) d(2)", "d(0) d(1) d(2) p(1) q")
    }

    test("an aggregate with two guards, one of them =, as with gringo (issue #27)") {
        // Expected answer sets: clingo 5.6.2's (answer sets separated by |, costs after ~).
        val programs = mapOf(
            // Every comparison with the variable itself, on either side.
            "p(X) :- X = #count{a} < X." to "",
            "p(X) :- X = #count{a} != X." to "",
            "p(X) :- X = #count{a} > X." to "",
            "p(X) :- X = #count{a} <= X." to "p(1)",
            "p(X) :- X = #count{a} >= X." to "p(1)",
            "p(X) :- X = #count{a} = X." to "p(1)",
            "p(X) :- X < #count{a} = X." to "",
            "p(X) :- X <= #count{a} = X." to "p(1)",
            // Every function, with elements that are not certain.
            "p(X) :- X = #count{a : q; b} < 2*X-1. {q}." to "|p(2) q",
            "p(X) :- X = #sum{1 : q; 2} > 5-X. {q}." to "|p(3) q",
            "p(X) :- X = #min{1 : q; 2} != 3-2*X. {q}." to "p(2)|q",
            "p(X) :- X-1 <= #max{1 : q; 0} = X. {q}." to "p(0)|p(1) q",
            // Nothing to count: #inf and #sup have no X+1, but they compare.
            "p(X) :- X = #max{1 : q} < X+1. {q}." to "|p(1) q",
            "p(X) :- X = #min{1 : q} > 1. {q}." to "p(#sup)|q",
            "p(X) :- X = #max{1 : q} < a. {q}." to "p(#inf)|p(1) q",
            // Arithmetic in the = guard, undefined arithmetic, intervals and pools.
            "p(X) :- X+1 = #count{a} < X+2." to "p(0)",
            "p(X) :- X+1 = #count{a} < X." to "",
            "p(X) :- X = #count{a} < 1/(X-1)." to "",
            "p(X) :- X = #count{a} < X+1..X+2." to "p(1)",
            "p(X) :- X = #count{a;b} = 1..X." to "p(2)",
            "p(X) :- 1..2 = #count{a;b} = X." to "p(2)",
            "p(X) :- X = #count{a} = (1;2)." to "p(1)",
            // Two =, either of which may assign.
            "p(X,Y) :- X = #count{a} = Y." to "p(1,1)",
            "p(X,Y) :- X+1 = #count{a} = Y+1." to "p(0,0)",
            "p(X) :- 2*X-1 = #count{a} = X." to "p(1)",
            "p(X) :- X = #count{a} = 2*X-1." to "p(1)",
            "p(X) :- X = #count{a} = X+1." to "",
            "p(X) :- 1 = #count{a : q; b} = X. {q}." to "p(1)|q",
            // The other guard has a variable that another literal binds, or that occurs in the elements.
            "p(X,Y) :- X = #count{a} < Y, Y = X+1." to "p(1,2)",
            "p(X,Y) :- X = #count{Y : q(Y)} < Y, q(Y). q(1..2)." to "p(1,2) q(1) q(2)",
            "p(X,Y) :- Y = #count{a : q(X)} = X, d(X). q(1). d(1..2)." to "d(1) d(2) p(1,1) q(1)",
            "p(X) :- X = #count{a : q(X)} = Y, d(X), e(Y). q(1). d(0..1). {e(0..1)}." to
                "d(0) d(1) q(1)|d(0) d(1) e(0) p(0) q(1)|d(0) d(1) e(0) e(1) p(0) p(1) q(1)|d(0) d(1) e(1) p(1) q(1)",
            // Negated, it assigns nothing: the two guards are one condition.
            "p(X) :- not X = #count{a} < X+1, d(X). d(0..2)." to "d(0) d(1) d(2) p(0) p(2)",
            "p(X) :- not X = #count{a} < X, d(X). d(0..2)." to "d(0) d(1) d(2) p(0) p(1) p(2)",
            // Other statements: a propositional head, a disjunction, a choice, constraints.
            "a :- X = #count{a} < X+1." to "a",
            "p(X) | q(X) :- X = #count{a} < X+1." to "p(1)|q(1)",
            "{p(X); p(Y) : d(Y), Y > X} :- X = #count{a} < X+1. d(1..2)." to "d(1) d(2)|d(1) d(2) p(1)|d(1) d(2) p(1) p(2)|d(1) d(2) p(2)",
            ":- X = #sum{1; 2 : q} < 2*X-2. {q}." to "",
            ":- X = #sum{1; 2 : q} < 2*X-1. {q}." to "",
            ":- X = #sum{1; 2 : q} >= 2*X-1. {q}." to "q",
            // Recursive.
            "r(X+1) :- X = #count{Y : r(Y), Y > 1} < X+1, d(X). d(0..1)." to "d(0) d(1) r(1)",
            "r(X) :- X = #sum{Y : r(Y)} < 2*X, d(X). {r(1); r(3)}. d(0..3)." to
                "d(0) d(1) d(2) d(3)|d(0) d(1) d(2) d(3) r(1)|d(0) d(1) d(2) d(3) r(1) r(3)|d(0) d(1) d(2) d(3) r(3)",
            "{r(X)} :- X = #max{Y : r(Y); 0} > X-1, d(X). {r(1)}. d(0..2)." to "d(0) d(1) d(2)|d(0) d(1) d(2) r(0)|d(0) d(1) d(2) r(1)",
            "a :- 1 = #count{1 : a; 2 : b} = 1. {b}." to "",
        )
        for ((text, expected) in programs) {
            withClue(text) { sortedAnswers(text) shouldBe expected.split('|').toSet() }
        }
    }

    test("a weak constraint whose aggregate has two guards on one variable (issue #27)") {
        // Costs: clingo 5.6.2's.
        fun costs(text: String) = costedAnswerList(text, SolveOptions(optimization = Optimization.IGNORE)).toMap()
        costs(":~ X = #sum{1; 2 : q} < X+1. [X] {q}.") shouldBe mapOf("" to mapOf(0L to 1L), "q" to mapOf(0L to 3L))
        costs(":~ X = #sum{1; 2 : q} < 2*X-1. [X] {q}.") shouldBe mapOf("" to emptyMap(), "q" to mapOf(0L to 3L))
    }

    test("two guards bind no more variables than with gringo (issue #27)") {
        for ((text, variables) in listOf(
            "p(X) :- 1 = #count{a : q(X)} = X. q(1)." to setOf("X"),
            "p(X) :- X = #count{a : q(X)} = 1. q(1)." to setOf("X"),
            "p(X,Y) :- X = #count{a} < Y." to setOf("Y"),
            "p(X) :- 1 = #count{a} < X." to setOf("X"),
            "p(X) :- not X = #count{a} < X+1." to setOf("X"),
        )) withClue(text) {
            val error = either { Kasp.solve(text).toList() }.leftOrNull().shouldBeInstanceOf<KaspError.UnsafeRule>()
            error.variables shouldBe variables
            // The message has the rule as written.
            error.message shouldContain kasp { parseProgram(text) }.statements.first().toString()
        }
    }

    test("a variable of an aggregate's comparison that occurs in its elements and nothing else binds is unsafe, as with gringo") {
        for (text in listOf(
            "p(X) :- X = #count{a : q(X); b : q(X)}. q(1).",
            "p(X) :- #count{X : q(X)} = X. q(1).",
            "p(X) :- X = #sum{1,Y : q(Y), Y < X}. q(1).",
        )) withClue(text) {
            ("X" in either { Kasp.solve(text).toList() }.leftOrNull().shouldBeInstanceOf<KaspError.UnsafeRule>().variables) shouldBe true
        }
        // Not in the elements: the aggregate assigns it.
        sortedAnswers("p(X) :- X = #count{a : q(Y); b : q(Y)}. q(1).") shouldBe setOf("p(2) q(1)")
    }

    /** Compares random programs of [generator] with the oracle; some are rejected as not convex. */
    suspend fun agreesWithOracle(name: String, seeds: List<Long>, generator: Arb<GlobalsProgram>) {
        var programs = 0
        var rejected = 0
        for (seed in seeds) {
            checkAll(fuzz(400, seed), generator) { p ->
                programs++
                val oracle = p.oracle()
                withClue(p.text) {
                    either { Kasp.solve(p.text).map { sortAtoms(it.toString()) }.toSet() }.fold(
                        { e ->
                            // Recursion through a non-convex aggregate (a negative #sum weight, or !=).
                            rejected++
                            e.shouldBeInstanceOf<KaspError.GroundingError>().detail shouldContain "is not supported (it is not"
                        },
                        { found -> found shouldBe oracle },
                    )
                }
            }
        }
        println("$name: $programs programs, $rejected rejected (not convex)")
        rejected shouldBeGreaterThan 0
        (rejected < programs / 4) shouldBe true
    }

    test("random programs with aggregates compared with a global variable agree with the oracle (issue #26)") {
        agreesWithOracle("aggregates compared with a global variable", listOf(261L, 262L, 263L), globalsPrograms())
    }

    test("random programs with aggregates with two guards, one of them =, agree with the oracle (issue #27)") {
        agreesWithOracle("aggregates with two guards", listOf(271L, 272L, 273L), globalsPrograms(assigning = true))
    }
})

/** The atoms of an answer set sorted by name. */
private fun sortAtoms(answerSet: String): String = answerSet.split(' ').filter { it.isNotEmpty() }.sorted().joinToString(" ")

// ---------------------------------------------------------------------------------------------
// Programs with one global variable X, over dom(1..k), whose aggregates are compared with X (or
// X+1, X-1, a number) and mention X in their elements, with a local variable Y in some. The oracle
// grounds them by hand, X and Y over the domain, and applies Ferraris' semantics as OracleSpec's.
// ---------------------------------------------------------------------------------------------

private sealed interface GTerm {
    /** The value for X = [x] and Y = [y]: an Int or a String. */
    fun value(x: Int, y: Int): Any

    data object X : GTerm {
        override fun value(x: Int, y: Int): Any = x
        override fun toString(): String = "X"
    }

    data object Y : GTerm {
        override fun value(x: Int, y: Int): Any = y
        override fun toString(): String = "Y"
    }

    /** `X+offset`. */
    data class Shifted(val offset: Int) : GTerm {
        override fun value(x: Int, y: Int): Any = x + offset
        override fun toString(): String = if (offset < 0) "X$offset" else "X+$offset"
    }

    data class Num(val n: Int) : GTerm {
        override fun value(x: Int, y: Int): Any = n
        override fun toString(): String = "$n"
    }

    data class Sym(val name: String) : GTerm {
        override fun value(x: Int, y: Int): Any = name
        override fun toString(): String = name
    }
}

/** `pred(arg)`, or the propositional atom `pred` if [arg] is null. `dom` holds for the whole domain. */
private data class GAtom(val pred: String, val arg: GTerm?) {
    fun name(x: Int, y: Int): String = if (arg == null) pred else "$pred(${arg.value(x, y)})"
    override fun toString(): String = if (arg == null) pred else "$pred($arg)"
}

private data class GLit(val atom: GAtom, val positive: Boolean) {
    override fun toString(): String = if (positive) "$atom" else "not $atom"
}

private data class GCmp(val left: GTerm, val op: String, val right: GTerm) {
    fun holds(x: Int, y: Int): Boolean = compare(left.value(x, y) as Int, op, right.value(x, y) as Int)
    override fun toString(): String = "$left $op $right"
}

private data class GElem(val terms: List<GTerm>, val condition: List<GLit>, val comparisons: List<GCmp>) {
    val usesY: Boolean = terms.any { it == GTerm.Y } || condition.any { it.atom.arg == GTerm.Y }
    override fun toString(): String =
        terms.joinToString(",") + if (condition.isEmpty() && comparisons.isEmpty()) "" else " : " + (condition + comparisons).joinToString(", ")
}

/** A guard `term op` before the aggregate ([lower]) or `op term` after it. */
private data class GGuard(val op: String, val term: GTerm)

private data class GAgg(val function: String, val elements: List<GElem>, val lower: GGuard?, val upper: GGuard?, val negated: Boolean) {
    override fun toString(): String =
        (if (negated) "not " else "") + (lower?.let { "${it.term} ${it.op} " } ?: "") + "$function{ " + elements.joinToString("; ") + " }" +
            (upper?.let { " ${it.op} ${it.term}" } ?: "")
}

private data class GRule(
    val kind: Kind,
    val head: List<GAtom>,
    val body: List<GLit>,
    val aggregates: List<GAgg>,
    /** The condition of each choice element (parallel to [head]), possibly empty. */
    val conditions: List<List<GLit>> = emptyList(),
) {
    private fun condition(i: Int) = conditions.getOrElse(i) { emptyList() }

    override fun toString(): String {
        val b = (body.map { it.toString() } + aggregates.map { it.toString() }).joinToString(", ")
        val h = when (kind) {
            Kind.RULE -> head.joinToString(" | ")
            Kind.CHOICE -> head.indices.joinToString("; ", "{", "}") { i ->
                "${head[i]}" + if (condition(i).isEmpty()) "" else " : " + condition(i).joinToString(", ")
            }
            Kind.CONSTRAINT -> ""
        }
        return when {
            b.isEmpty() -> "$h."
            h.isEmpty() -> ":- $b."
            else -> "$h :- $b."
        }
    }

    /** Whether X occurs in the rule (then it is ground once per value of X). */
    val usesX: Boolean = toString().contains('X')
}

private fun compare(a: Int, op: String, b: Int): Boolean = when (op) {
    "<" -> a < b
    "<=" -> a <= b
    "=" -> a == b
    "!=" -> a != b
    ">=" -> a >= b
    else -> a > b
}

private fun flip(op: String): String = when (op) {
    "<" -> ">"
    "<=" -> ">="
    ">=" -> "<="
    ">" -> "<"
    else -> op
}

private class GlobalsProgram(val domain: Int, val atoms: List<String>, val rules: List<GRule>) {
    val text: String = "dom(1..$domain).\n" + rules.joinToString("\n")

    override fun toString(): String = text

    private val index: Map<String, Int> = atoms.withIndex().associate { it.value to it.index }
    private val values = 1..domain

    private fun formula(l: GLit, x: Int, y: Int): PropFormula {
        val atom = if (l.atom.pred == "dom") PropFormula.TRUE else PropFormula.Var(index.getValue(l.atom.name(x, y)))
        return if (l.positive) atom else PropFormula.not(atom)
    }

    private fun conjunction(ls: List<GLit>, x: Int, y: Int) = PropFormula.And(ls.map { formula(it, x, y) })

    /** Ferraris' formula of the aggregate for X = [x]: see AggLiteral.formula in OracleSpec. */
    private fun formula(a: GAgg, x: Int): PropFormula {
        val ground = a.elements.flatMap { e ->
            (if (e.usesY) values.toList() else listOf(0)).filter { y -> e.comparisons.all { it.holds(x, y) } }
                .map { y -> e.terms.map { it.value(x, y) } to conjunction(e.condition, x, y) }
        }
        val guards = listOfNotNull(
            a.lower?.let { flip(it.op) to it.term.value(x, 0) as Int },
            a.upper?.let { it.op to it.term.value(x, 0) as Int },
        )
        fun holds(tuples: Set<List<Any>>): Boolean {
            val weights by lazy { tuples.map { it.first() as Int } }
            // #min of nothing is #sup, #max #inf: above and below every number.
            fun cmp(op: String, bound: Int): Boolean = when (a.function) {
                "#count" -> compare(tuples.size, op, bound)
                "#sum" -> compare(weights.sum(), op, bound)
                "#min" -> if (weights.isEmpty()) op in setOf(">", ">=", "!=") else compare(weights.min(), op, bound)
                else -> if (weights.isEmpty()) op in setOf("<", "<=", "!=") else compare(weights.max(), op, bound)
            }
            return guards.all { (op, bound) -> cmp(op, bound) }
        }
        val n = ground.size
        val parts = (0 until (1 shl n)).mapNotNull { mask ->
            val inside = (0 until n).filter { mask and (1 shl it) != 0 }
            if (holds(inside.mapTo(HashSet()) { ground[it].first })) return@mapNotNull null
            PropFormula.Implies(PropFormula.And(inside.map { ground[it].second }), PropFormula.Or((0 until n).filter { it !in inside }.map { ground[it].second }))
        }
        val f = PropFormula.And(parts)
        return if (a.negated) PropFormula.not(f) else f
    }

    private fun formula(r: GRule): PropFormula = PropFormula.And(
        (if (r.usesX) values.toList() else listOf(0)).map { x ->
            val body = PropFormula.And(r.body.map { formula(it, x, 0) } + r.aggregates.map { formula(it, x) })
            fun atom(a: GAtom) = PropFormula.Var(index.getValue(a.name(x, 0)))
            val head = when (r.kind) {
                Kind.RULE -> PropFormula.Or(r.head.map(::atom))
                Kind.CHOICE -> PropFormula.And(
                    r.head.mapIndexed { i, h ->
                        PropFormula.Implies(
                            conjunction(r.conditions.getOrElse(i) { emptyList() }, x, 0),
                            PropFormula.Or(listOf(atom(h), PropFormula.not(atom(h)))),
                        )
                    },
                )
                Kind.CONSTRAINT -> PropFormula.FALSE
            }
            PropFormula.Implies(body, head)
        },
    )

    /** The answer sets, each with its atoms (and those of dom) sorted by name. */
    fun oracle(): Set<String> {
        val program = PropFormula.And(rules.map(::formula))
        val dom = values.map { "dom($it)" }
        val result = HashSet<String>()
        for (mask in 0 until (1 shl atoms.size)) {
            val m = atoms.indices.filter { mask and (1 shl it) != 0 }.toSet()
            if (!program.holds(m)) continue
            val reduct = program.reduct(m)
            val elements = m.toList()
            val minimal = (0 until (1 shl elements.size) - 1).none { subMask ->
                reduct.holds(elements.filterIndexed { i, _ -> subMask and (1 shl i) != 0 }.toSet())
            }
            if (minimal) result += (dom + m.map { atoms[it] }).sorted().joinToString(" ")
        }
        return result
    }
}

/**
 * Programs of two to five rules with aggregates (`#count`, `#sum`, `#min`, `#max`, sometimes two
 * in a body, sometimes negated) compared with X, X+1, X-1 or a number, with `=` most often, on
 * either side or both; their elements mention X (as a tuple term or in the condition) about half
 * of the time, and a local Y bound by its condition in some. X is bound by dom(X) or by an atom
 * that rules derive, so aggregates are often recursive. Some facts and choices make atoms possible.
 *
 * With [assigning], every aggregate has two guards, one of them `=`, mostly on X, which the
 * aggregate then assigns if its elements do not mention X, and the other any comparison.
 */
private fun globalsPrograms(assigning: Boolean = false): Arb<GlobalsProgram> = arbitrary { rs ->
    val r: Random = rs.random
    val domain = if (r.nextInt(100) < 70) 2 else 3
    val preds = if (domain == 2) listOf("p", "q", "s") else listOf("p", "q")
    val atoms = preds.flatMap { p -> (1..domain).map { "$p($it)" } } + "r"
    fun pred() = preds.random(r)
    fun num() = GTerm.Num(r.nextInt(1, domain + 1))
    fun groundAtom() = if (r.nextInt(100) < 25) GAtom("r", null) else GAtom(pred(), num())
    fun atom(hasX: Boolean) = if (hasX && r.nextInt(100) < 60) GAtom(pred(), GTerm.X) else groundAtom()
    fun lit(hasX: Boolean) = GLit(atom(hasX), r.nextInt(100) < 75)
    fun op() = listOf("=", "=", "=", "!=", "<", "<=", ">", ">=").random(r)

    fun element(function: String, hasX: Boolean, allowY: Boolean): GElem {
        val y = allowY && r.nextInt(100) < 40
        val weight = if (function == "#sum" && r.nextInt(100) < 10) GTerm.Num(-1) else GTerm.Num(r.nextInt(0, 4))
        val roll = r.nextInt(100)
        val first = when {
            hasX && roll < 30 -> GTerm.X
            y && roll < 55 -> GTerm.Y
            function == "#count" && roll < 70 -> GTerm.Sym("a")
            else -> weight
        }
        val terms = listOf(first) + if (r.nextInt(100) < 60) listOf(GTerm.Sym("e${r.nextInt(3)}")) else emptyList()
        val binder = if (y) listOf(GLit(GAtom(if (r.nextInt(100) < 30) "dom" else pred(), GTerm.Y), true)) else emptyList()
        val others = List(if (binder.isEmpty() || r.nextBoolean()) r.nextInt(1, 3) else 0) {
            if (y && r.nextInt(100) < 25) GLit(GAtom(pred(), GTerm.Y), r.nextBoolean()) else lit(hasX)
        }
        val comparisons = if (y && r.nextInt(100) < 40) {
            listOf(GCmp(GTerm.Y, listOf("<", "<=", "!=", "=", ">").random(r), if (hasX && r.nextInt(100) < 80) GTerm.X else num()))
        } else {
            emptyList()
        }
        return GElem(terms, (binder + others).distinct(), comparisons)
    }

    fun guardTerm(hasX: Boolean): GTerm {
        val roll = r.nextInt(100)
        return when {
            !hasX || roll < 15 -> GTerm.Num(r.nextInt(0, 4))
            roll < 75 -> GTerm.X
            else -> GTerm.Shifted(if (r.nextBoolean()) 1 else -1)
        }
    }

    fun aggregate(hasX: Boolean): GAgg {
        val function = listOf("#count", "#count", "#sum", "#sum", "#min", "#max").random(r)
        var yUsed = false
        val elements = List(r.nextInt(1, 4)) {
            element(function, hasX, allowY = !yUsed).also { if (it.usesY) yUsed = true }
        }
        val roll = r.nextInt(100)
        val (lower, upper) = when {
            assigning -> {
                val assigned = GGuard("=", if (hasX && r.nextInt(100) < 70) GTerm.X else guardTerm(hasX))
                val other = GGuard(op(), guardTerm(hasX))
                if (roll < 50) assigned to other else other to assigned
            }
            roll < 15 -> GGuard(listOf("<", "<=").random(r), guardTerm(hasX)) to GGuard(listOf("<", "<=").random(r), guardTerm(hasX))
            roll < 55 -> GGuard(op(), guardTerm(hasX)) to null
            else -> null to GGuard(op(), guardTerm(hasX))
        }
        return GAgg(function, elements, lower, upper, negated = r.nextInt(100) < 15)
    }

    fun rule(): GRule {
        val hasX = r.nextInt(100) < 90
        val kind = r.nextInt(100).let { if (it < 60) Kind.RULE else if (it < 80) Kind.CHOICE else Kind.CONSTRAINT }
        val binder = if (hasX) listOf(GLit(GAtom(if (r.nextInt(100) < 70) "dom" else pred(), GTerm.X), true)) else emptyList()
        val body = (binder + List(r.nextInt(0, 3)) { lit(hasX) }).distinct()
        val aggregates = List(if (r.nextInt(100) < 20) 2 else 1) { aggregate(hasX) }
        val head = when (kind) {
            Kind.RULE -> List(if (r.nextInt(100) < 15) 2 else 1) { atom(hasX) }.distinct()
            Kind.CHOICE -> List(r.nextInt(1, 3)) { atom(hasX) }.distinct()
            Kind.CONSTRAINT -> emptyList()
        }
        val conditions = if (kind == Kind.CHOICE) head.map { if (r.nextInt(100) < 30) listOf(lit(hasX)) else emptyList() } else emptyList()
        return GRule(kind, head, body, aggregates, conditions)
    }

    /** A fact, a choice of a ground atom, or a choice of p(X) for all X. */
    fun simple(): GRule = when (r.nextInt(3)) {
        0 -> GRule(Kind.RULE, listOf(groundAtom()), emptyList(), emptyList())
        1 -> GRule(Kind.CHOICE, listOf(groundAtom()), emptyList(), emptyList())
        else -> GRule(Kind.CHOICE, listOf(GAtom(pred(), GTerm.X)), listOf(GLit(GAtom("dom", GTerm.X), true)), emptyList())
    }

    val rules = List(r.nextInt(1, 4)) { rule() } + List(r.nextInt(0, 4)) { simple() }
    GlobalsProgram(domain, atoms, rules.shuffled(r))
}
