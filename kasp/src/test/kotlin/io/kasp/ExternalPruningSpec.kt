package io.kasp

import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldNotContain
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.property.Arb
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.element
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.checkAll

/**
 * Whether a rule defines an external atom (which then loses its external value) does not depend on
 * which instances the grounder prunes (issue #29). The answer sets are those of clingo 5.6.2
 * (`--eq=0`), unless a test says otherwise.
 */
internal class ExternalPruningSpec : FunSpec({

    /** The answer sets of `#external a. [true]` with the choice `{b}` and [rules]: [defined] if the rules define a. */
    fun defines(rules: String, defined: Boolean) {
        val expected = if (defined) setOf("", "b") else setOf("a", "a b")
        answers("#external a. [true] {b}. $rules") shouldBe expected
        answers("#external a. [free] {b}. $rules") shouldBe if (defined) expected else expected + setOf("", "b")
    }

    context("the guards of `s = #agg{...} op t` are judged one by one, as gringo does") {
        for (guards in listOf("1 = %s > 1", "1 = %s != 1", "1 = %s = 2", "0 < %s = 0", "X = %s > X", "X = %s = X+1")) {
            val aggregate = guards.replace("%s", "#count{1 : b; 2 : b}")
            test("a :- $aggregate.") { defines("a :- $aggregate.", defined = true) }
        }

        test("the heads of all instances are defined, also of those that the comparison of the guards drops") {
            answers("#external a(0..4). [true] a(X) :- X = #count{1 : b; 2 : b} > 1. {b}.") shouldBe
                setOf("a(3) a(4)", "a(2) a(3) a(4) b")
            // Written as a literal of its own, the comparison is false in two of them.
            answers("#external a(0..4). [true] a(X) :- X = #count{1 : b; 2 : b}, X > 1. {b}.") shouldBe
                setOf("a(0) a(1) a(3) a(4)", "a(0) a(1) a(2) a(3) a(4) b")
        }
    }

    context("an aggregate is false if no value in its range satisfies its guards") {
        for ((aggregate, defined) in listOf(
            "#count{1 : b; 2 : b} > 5" to false,
            "not #count{1 : b; 2 : b} < 5" to false,
            "#count{1 : b; 2 : b} = 1" to true,
            "1 < #count{1 : b; 2 : b} < 1" to false,
            // The range is dense: gringo does not ask whether there is an integer between the guards.
            "1 < #count{1 : b; 2 : b} < 2" to true,
            "1 <= #count{1 : b; 2} < 1" to false,
            "0 != #count{1 : b} != 1" to true,
            "#sum{2 : b; 4 : b} = 3" to true,
            "#sum{2 : b; -1 : b} = -2" to false,
            "#sum{2 : b; -1 : b} = -1" to true,
            "#max{1 : b; 3 : b} = 0" to true,
            "#max{1 : b; 3 : b} = 4" to false,
            "#max{1 : b; 3 : b; 2} = 1" to false,
            "#min{1 : b; 3 : b} = 2" to true,
            "#min{1 : b; 3 : b} < 1" to false,
            "#min{1 : b; 3 : b; 2} > 2" to false,
            "#min{1 : b; x : b} = \"s\"" to true,
        )) test("a :- $aggregate.") { defines("a :- $aggregate.", defined) }

        test("an already-bound equality guard is judged by the range, not its assignment candidates") {
            answers(
                "d(1..3). {b}. #external p(1..3). [true] " +
                    "p(X) :- d(X), X = #max{1:b; 3:b}.",
            ).map { it.split(' ').sorted().joinToString(" ") } shouldBe
                setOf("d(1) d(2) d(3)", "b d(1) d(2) d(3) p(3)")
        }

        test("the range of a sum does not overflow") {
            defines("a :- #sum{9223372036854775807 : b; 1 : b} > 0.", defined = true)
        }
    }

    test("the example of the issue: the instance for 0 defines s(0), so there is no answer set") {
        answers("d(0). d(1). d(2). s(X) :- X = #count{ B : s(B) }, X = #max{ 1,A : s(A) }, X < 3. #external s(X) : d(X). [true]") shouldBe emptySet()
        answers("d(0). d(1). d(2). s(X) :- X = #count{ B : s(B) }, X = #max{ 1,A : s(A) }, X < 3. #external s(X) : d(X). [free]") shouldBe
            setOf("d(0) d(1) d(2)")
    }

    context("other atoms defined by pruned instances count too") {
        val c = "c :- 1 = #count{1 : b; 2 : b} > 1."
        test("in a positive body") {
            defines("a :- c. $c", defined = true)
            defines("a :- c. c :- #count{1 : b} > 5.", defined = false)
        }
        test("in a negative body") {
            answers("#external a. [true] {b}. a :- not d. d :- not c. $c") shouldBe setOf("d", "b d")
            answers("#external a. [true] {b}. a :- not c. c :- #count{1; 2 : b} >= 1.") shouldBe setOf("a c", "a b c")
        }
        test("in an aggregate, a choice and a disjunction") {
            defines("a :- #count{1 : c} > 0. $c", defined = true)
            defines("{a : c}. $c", defined = true)
            defines("a | e :- c. $c", defined = true)
        }
        test("in the conditions of the declaration") {
            answers("#external a : c. [true] q :- a. {b}. $c") shouldBe setOf("a q", "a b q")
            answers("#external a : c. [true] q :- a. {b}. c :- #count{1 : b} > 3.") shouldBe setOf("", "b")
        }
        test("a loop through an aggregate is founded only on what can be derived") {
            answers("#external a. [true] a :- c. c :- #count{1 : c} >= 1.") shouldBe setOf("a")
        }
    }

    test("the pruned instances of a recursive aggregate define atoms for the other rules of its component") {
        // q(1) is defined by `1 > #count{...} = 1`, so the sum in the rule for c may be 3 (the range), and c is defined.
        answers(
            "{g}. #external c. [true] a :- c, g. c :- 3 = #sum{ Z : q(Z); 2 : g }. q(X) :- X = #count{ 0 : not a } < 1.",
        ) shouldBe setOf("", "g")
    }

    context("if the instances that define external atoms are too many, the solver's ground program decides") {
        // c never holds, and the solver's ground program has no rule for it.
        val c = "{b}. c :- 1 = #count{1 : b; 2 : b} > 1."

        test("where gringo does not stop") {
            answers("#external p(5). [true] p(X) :- X = #count{ Y : p(Y) } < 1.") shouldBe setOf("p(5)")
            answers("#external p(5). [true] p(1). p(X) :- X = #sum{ Y : p(Y); Y+1,0 : p(Y) } < 1.") shouldBe setOf("p(1) p(5)")
            answers("$c p(0) :- c. p(X+1) :- p(X). a :- p(5). #external a. [true]") shouldBe setOf("a", "a b")
            // A join of a later component over the atoms of one that has no end.
            answers("{p(X)} :- X = #count{Y : p(Y)} < 2. q(X,Y,Z) :- p(X), p(Y), p(Z). a :- q(1,2,3). #external a. [true]") shouldBe setOf("a")
        }
        test("where gringo would take long") {
            answers("$c p(1..1000000000) :- c. a :- p(5). #external a. [true]") shouldBe setOf("a", "a b")
            answers("$c p(1..40000) :- c. a :- p(X), p(Y), X+Y < 0. #external a. [true]") shouldBe setOf("a", "a b")
        }
        test("the rules that encode a recursive aggregate count, and so do the atoms that other instances define") {
            answers("$c p(0) :- c. p(X+1) :- p(X). a :- not p(3), #count{1 : a; 2 : b} >= 1. #external a. [true]") shouldBe setOf("", "a b")
        }
        test("the solver's grounding still reports its own errors") {
            val error = either { Kasp.solve("{y(1..17)}. s(S) :- S = #sum{2**X : y(X)}, S < 3. #external s(5). [true]") }.leftOrNull()
            error?.message shouldContain "too many possible values"
        }
    }

    test("the limit on the instances leaves room where gringo stops") {
        answers("#external p(2..4). [true] p(X) :- X = #count{ Y : p(Y), Y < 9 } < 2.") shouldBe emptySet()
        answers("p(0). p(X+1) :- p(X), X < 50000, 1 = #max{1 : b; 2 : b} > 1. {b}. #external p(50000). [true]") shouldBe setOf("p(0)", "b p(0)")
    }

    test("for a choice, the tautology test is for each head atom") {
        answers("{b}. {a; c} :- a, b. #external a. [true] #external c. [true]") shouldBe setOf("a", "a b", "a b c")
        answers("{b}. a | c :- a, b. #external a. [true] #external c. [true]") shouldBe setOf("a c", "a b c")
    }

    test("a constraint with one literal does not make the body of a rule false: clingo gives a") {
        answers("{a} :- b. :- b. {b}. #external a. [true]") shouldBe setOf("")
    }

    test("property: a program with `s = #agg{...} op t` has the answer sets of the one with two aggregates, whose instances are not pruned") {
        // The aggregates are not recursive: #count{...} != 1 as an aggregate of its own could not be recursive.
        val literals = listOf("b", "c", "not b", "c, not b", "b, c")
        val element = Arb.bind(Arb.int(0..3), Arb.element(literals + "")) { w, l -> if (l.isEmpty()) "$w" else "$w : $l" }
        val aggregate = Arb.bind(Arb.element("#count", "#sum", "#min", "#max"), Arb.list(element, 1..3)) { f, es -> "$f{${es.joinToString("; ")}}" }
        val rule = Arb.bind(
            aggregate,
            Arb.element("X", "0", "1", "2"),
            Arb.element("<", "<=", ">", ">=", "!=", "="),
            Arb.element("0", "1", "2", "3"),
            Arb.element("a(%s)", "a(0)", "a(1) | a(2)", "{a(2) : c}", "e"),
            Arb.element("", ", b", ", not e", ", not a(3)"),
        ) { agg, s, op, t, head, rest ->
            val h = head.replace("%s", s)
            "$h :- $s = $agg $op $t$rest." to "$h :- $s = $agg, $agg $op $t$rest."
        }
        val plain = Arb.element("a(0) :- e.", "a(1) :- not e.", "d :- not e. a(2) :- not d.", "a(3) :- a(0), b.")
        val values = Arb.list(Arb.element("true", "free", "false"), 4..4)
        checkAll(fuzz(400, seed = 2901), Arb.list(rule, 1..3), plain, values) { rules, chain, (v0, v1, v2, v3) ->
            fun program(form: (Pair<String, String>) -> String) =
                "{b; c}. $chain ${rules.joinToString(" ", transform = form)} " +
                    listOf(v0, v1, v2, v3).withIndex().joinToString(" ") { (i, v) -> "#external a($i). [$v]" }
            answers(program { it.first }) shouldBe answers(program { it.second })
        }
    }

    test("only the external atoms depend on the pruned instances; they are not in the ground program") {
        val ground = kasp { groundText(parseProgram("#external a. [true] #external e. [true] a :- X = #count{1 : b; 2 : b} > 1. {b}."), GroundParallelism()) }
        ground.lines().filter { it.isNotBlank() }.toSet() shouldBe setOf("e.", "{b}.", "a :- #count{1:b;2:b}=2.")
        ground.lines() shouldNotContain "a."
    }

    test("a free external atom in a tautology stays free: clingo makes it false only with its default preprocessing") {
        answers("#external a. [free] a :- a.") shouldBe setOf("", "a")
    }
})
