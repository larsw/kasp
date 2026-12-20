package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.Aggregate
import io.kasp.syntax.AggregateElement
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.AggFunction
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.ChoiceElement
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Guard
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.Term
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.checkAll
import kotlin.random.Random

/**
 * The scopes of variables (issue #31): a variable that occurs only in elements of choices and
 * aggregates is local to each of them, whatever its name in the others.
 *
 * clingo (5.6.2 and 5.8.3) does the same, except for a choice with a single element and no bounds: it
 * moves the condition of the element to the body first, which makes its variables global. So
 * `{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1.` is `{p(Y)} :- q(Y), #count{Y : r(Y)} >= 1.` there, while
 * `0 {p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1.`, which means the same, has the variables of kasp. The
 * answer sets expected here of such choices are therefore those of clingo with the bound `0` added.
 */
internal class LocalVariablesSpec : FunSpec({

    fun sortedAnswers(text: String): Set<String> = answers(text).mapTo(HashSet(), ::sortAtoms)

    fun error(text: String): KaspError =
        either<KaspError, Int> { Kasp.solve(text).count() }.leftOrNull() ?: error("accepted: $text")

    test("a variable local to a choice element is another one in an aggregate (issue #31)") {
        // Expected answer sets: clingo 5.6.2's, see above (answer sets separated by |).
        val programs = mapOf(
            // As reported; the aggregate false; and over an atom that is not a fact.
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1. q(1..2). r(3)." to
                "p(1) p(2) q(1) q(2) r(3)|p(1) q(1) q(2) r(3)|p(2) q(1) q(2) r(3)|q(1) q(2) r(3)",
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 2. q(1..2). r(2)." to "q(1) q(2) r(2)",
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 2. q(2). r(1). {r(2)}." to "p(2) q(2) r(1) r(2)|q(2) r(1) r(2)|q(2) r(1)",
            // Both tuples of the aggregate count, not only that of the element's Y: 1+2 = 3.
            "{p(Y) : q(Y)} :- #sum{Y : r(Y)} = 3. q(1). r(1..2)." to "p(1) q(1) r(1) r(2)|q(1) r(1) r(2)",
            // Several elements, aggregates (one negated) and a bound.
            "{p(Y) : q(Y); s(Y) : r(Y)} 1 :- #count{Y : r(Y)} >= 1, not #sum{Y : q(Y)} > 3. q(1..2). r(1)." to
                "p(1) q(1) q(2) r(1)|p(2) q(1) q(2) r(1)|q(1) q(2) r(1)|q(1) q(2) r(1) s(1)",
            "1 {p(X) : q(X,Y), not r(Y)} :- #max{Y : r(Y)} = 3, #min{X,Y : q(X,Y)} = 1. q(1,2). q(2,3). r(3)." to
                "p(1) q(1,2) q(2,3) r(3)",
            // Assignments: of the bound of the choice, and of a variable of an element.
            "{p(Y) : q(Y)} N :- N = #count{Y : r(Y)}. q(1..2). r(5)." to "p(1) q(1) q(2) r(5)|p(2) q(1) q(2) r(5)|q(1) q(2) r(5)",
            "{p(Y) : q(Y)} :- Y = #count{X : r(X)}, #sum{X : q(X)} = 3. q(1..2). r(5)." to "p(1) q(1) q(2) r(5)|q(1) q(2) r(5)",
            // A condition without positive atoms, one derived through the choice, and a recursive aggregate.
            "{p(Y) : Y = 1..2} :- #count{Y : r(Y)} = 1. r(5)." to "p(1) p(2) r(5)|p(1) r(5)|p(2) r(5)|r(5)",
            "{p(Y) : p(X), e(X,Y)} :- #sum{Y,X : e(X,Y)} = 5. p(1). e(1,2). e(2,3)." to
                "e(1,2) e(2,3) p(1)|e(1,2) e(2,3) p(1) p(2)|e(1,2) e(2,3) p(1) p(2) p(3)",
            "{p(Y) : q(Y)} :- #count{Y : p(Y)} >= 1. q(1..2). {p(3)}." to
                "p(1) p(2) p(3) q(1) q(2)|p(1) p(3) q(1) q(2)|p(2) p(3) q(1) q(2)|p(3) q(1) q(2)|q(1) q(2)",
            // Solving for a variable beside them (X, from d(X+1)).
            "{p(X,Y) : q(Y)} :- d(X+1), #count{Y : r(Y)} >= 1. d(3). q(1). r(5)." to "d(3) p(2,1) q(1) r(5)|d(3) q(1) r(5)",
        )
        for ((text, expected) in programs) withClue(text) { sortedAnswers(text) shouldBe expected.split('|').toSet() }
    }

    test("a variable that occurs outside elements is the same one in all of them (issue #31)") {
        // Expected answer sets: clingo 5.6.2's, see above.
        val programs = mapOf(
            // In a body literal, an equality, the guard of another aggregate (#26), the bound of the choice.
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1, d(Y). q(1..2). r(2..3). d(1..3)." to
                "d(1) d(2) d(3) p(2) q(1) q(2) r(2) r(3)|d(1) d(2) d(3) q(1) q(2) r(2) r(3)",
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1, Y = 1..2. q(1..2). r(2..3)." to
                "p(2) q(1) q(2) r(2) r(3)|q(1) q(2) r(2) r(3)",
            "{p(Y) : q(Y)} :- Y = #count{Z : r(Z)}, #sum{Y : r(Y)} >= 1. q(1..2). r(1)." to "p(1) q(1) q(2) r(1)|q(1) q(2) r(1)",
            "{p(Y) : q(Y)} :- Y = #count{Z : r(Z)}, #sum{Y : r(Y)} >= 1. q(1..2). r(2)." to "q(1) q(2) r(2)",
            "Y {p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1, q(Y). q(1). r(1)." to "p(1) q(1) r(1)",
            // Elements of aggregates only, in the other statements.
            "p(X) :- d(X), #count{Y : r(Y)} >= X, #sum{Y : q(Y)} <= 1. d(1..2). r(5). q(1)." to "d(1) d(2) p(1) q(1) r(5)",
            "a | b :- #count{Y : r(Y)} = 1, #sum{Y : q(Y)} = 3. r(5). q(1..2)." to "a q(1) q(2) r(5)|b q(1) q(2) r(5)",
            ":- #count{Y : r(Y)} = 1, #sum{Y : q(Y)} = 3. {r(5)}. q(1..2)." to "q(1) q(2)",
            ":~ #count{Y : r(Y)} = 1, #sum{Y : q(Y)} = 3. [1] {r(5)}. q(1..2)." to "q(1) q(2)",
            "#minimize{Y : r(Y); 1,Y : q(Y)}. 1 {r(1;2)}. 1 {q(Y) : r(Y)}." to "q(1) r(1)",
        )
        for ((text, expected) in programs) withClue(text) { sortedAnswers(text) shouldBe expected.split('|').toSet() }
    }

    test("a rule with a variable that is unsafe in its scope is rejected, with the names as written (issue #31)") {
        // gringo rejects each of these too (those with a single element and no bounds once it has the bound 0, see above).
        fun unsafe(rule: String, vararg variables: String) = KaspError.UnsafeRule(rule, variables.toSet())
        val programs = mapOf(
            // In the choice element, though the aggregate binds its own Y; and the other way round.
            "{p(Y)} :- #count{Y : r(Y)} >= 1." to unsafe("{p(Y)} :- #count{Y:r(Y)}>=1.", "Y"),
            "{p(Y) : not q(Y)} :- #count{Y : r(Y)} >= 1." to unsafe("{p(Y):not q(Y)} :- #count{Y:r(Y)}>=1.", "Y"),
            "{p(Y) : q(Y)} :- #count{Y : not r(Y)} >= 1." to unsafe("{p(Y):q(Y)} :- #count{Y:not r(Y)}>=1.", "Y"),
            // Global, as it occurs in a guard, a negative literal, a bound, the head, the weight.
            "{p(Y) : q(Y)} :- Y = #count{Y : r(Y)}." to unsafe("{p(Y):q(Y)} :- Y=#count{Y:r(Y)}.", "Y"),
            "{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1, not d(Y)." to unsafe("{p(Y):q(Y)} :- #count{Y:r(Y)}>=1, not d(Y).", "Y"),
            "Y {p(X) : q(X)} :- #count{Y : r(Y)} >= 1." to
                unsafe(":- #count{Y:r(Y)}>=1, not Y<=#count{(\"p\",X):p(X),q(X)}.", "X", "Y"),
            "Y {p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1." to
                unsafe(":- #count{Y:r(Y)}>=1, not Y<=#count{(\"p\",Y):p(Y),q(Y)}.", "Y"),
            "p(Y) :- #count{Y : r(Y)} >= 1." to unsafe("p(Y) :- #count{Y:r(Y)}>=1.", "Y"),
            "p(Y) | q(Y) :- #count{Y : r(Y)} >= 1." to unsafe("p(Y) | q(Y) :- #count{Y:r(Y)}>=1.", "Y"),
            ":~ #count{Y : r(Y)} >= 1. [Y]" to unsafe(":~ #count{Y:r(Y)}>=1. [Y@0]", "Y"),
        )
        for ((text, expected) in programs) withClue(text) { error(text) shouldBe expected }
        // The message does not explain what binds a variable because of arithmetic on another one of its name.
        error("{p(Y) : not q(Y)} :- #count{Y+1 : r(Y)} >= 1.").message shouldBe
            "unsafe variable(s) Y in rule: {p(Y):not q(Y)} :- #count{(Y+1):r(Y)}>=1."
    }

    test("variables of a program built from objects may have any name") {
        // The variable Y of the aggregate is renamed, not to one of the rule's.
        fun atom(p: String, vararg vars: String) = Atom(p, vars.map { Term.Var(it) })
        fun fact(p: String, n: Long) = Rule(Disjunction(listOf(Atom(p, listOf(Term.Num(n))))))
        val count = Aggregate(
            AggFunction.COUNT,
            listOf(AggregateElement(listOf(Term.Var("Y"), Term.Var("Y#")), listOf(AtomLiteral(atom("r", "Y")), AtomLiteral(atom("r", "Y#"))))),
            upper = Guard(CmpOp.EQ, Term.Num(4)),
        )
        val choice = Rule(Choice(listOf(ChoiceElement(atom("p", "Y"), listOf(AtomLiteral(atom("q", "Y")))))), listOf(AggregateLiteral(count)))
        val program = Program(listOf(choice, fact("q", 1), fact("r", 1), fact("r", 2)))
        kasp { Kasp.solve(program).map { sortAtoms(it.toString()) }.toSet() } shouldBe setOf("p(1) q(1) r(1) r(2)", "q(1) r(1) r(2)")
    }

    test("a bound that always holds, or a second element, does not change the scopes of a choice") {
        // What clingo gets different answers for; see above.
        val expected = setOf("p(1) p(2) q(1) q(2) r(3)", "p(1) q(1) q(2) r(3)", "p(2) q(1) q(2) r(3)", "q(1) q(2) r(3)")
        for (head in listOf("{p(Y) : q(Y)}", "0 {p(Y) : q(Y)}", "{p(Y) : q(Y)} 5", "{p(Y) : q(Y); p(Y) : q(Y)}", "{p(Z) : q(Z)}")) {
            withClue(head) { sortedAnswers("$head :- #count{Y : r(Y)} >= 1. q(1..2). r(3).") shouldBe expected }
        }
    }

    test("the names of local variables do not matter") {
        var accepted = 0
        checkAll(fuzz(1500, 31), scopedPrograms()) { (shared, apart) ->
            withClue("$shared\n$apart") {
                val expected = either { Kasp.solve(apart).map { sortAtoms(it.toString()) }.toSet() }
                val actual = either { Kasp.solve(shared).map { sortAtoms(it.toString()) }.toSet() }
                expected.fold(
                    { e -> actual.leftOrNull()?.javaClass shouldBe e.javaClass },
                    { sets -> actual.getOrNull() shouldBe sets; accepted++ },
                )
            }
        }
        accepted shouldBeGreaterThan 1000
    }
})

/** A program in which elements share the names of their local variables, and the same one in which each element has its own. */
private data class ScopedProgram(val shared: String, val apart: String)

private fun scopedPrograms(): Arb<ScopedProgram> = arbitrary { rs ->
    val random = rs.random
    val facts = listOf("d(1..2).", "e(1,2).", "e(2,${random.nextInt(1, 4)}).", "{${letter(random)}(1..2)}.", "${letter(random)}(${random.nextInt(1, 4)}).")
    val rules = List(random.nextInt(1, 3)) { scopedRule(random) }
    ScopedProgram((facts + rules.map { it(false) }).joinToString(" "), (facts + rules.map { it(true) }).joinToString(" "))
}

private fun letter(random: Random): String = listOf("p", "q", "r").random(random)

/** A choice rule; its argument says whether the local variables X and Y (but not the global G) have names of their own in each element. */
private fun scopedRule(random: Random): (Boolean) -> String {
    val global = random.nextInt(3) == 0
    fun element(tuple: (String) -> String): String {
        val (x, y) = listOf("X", "Y").shuffled(random)
        val condition = when (random.nextInt(5)) {
            0 -> "e($x,$y)"
            1 -> "e($y,$x), not ${letter(random)}($y)"
            2 -> "${letter(random)}($x), ${letter(random)}($y), $x <= $y"
            3 -> if (global) "${letter(random)}($x), $x != G" else "${letter(random)}($x), $x < 3"
            else -> "${letter(random)}($x)"
        }
        return "${tuple(x)} : $condition"
    }
    val head = List(random.nextInt(1, 3)) { letter(random).let { p -> element { "$p($it)" } } }
    val aggregates = List(random.nextInt(1, 4)) {
        val function = listOf("#count", "#sum", "#min", "#max").random(random)
        // No equality or !=: recursion through them may be an error, as may negative weights.
        val comparison = listOf(">= 1", ">= 2", "<= 2", "> 0").random(random)
        Triple(if (random.nextInt(5) == 0) "not $function" else function, List(random.nextInt(1, 3)) { element { it } }, comparison)
    }
    val bound = if (random.nextInt(4) == 0) " 1" else ""
    return { apart ->
        var n = 0
        fun names(element: String) = if (!apart) element else (++n).let { i -> element.replace("X", "X$i").replace("Y", "Y$i") }
        val body = aggregates.map { (f, elements, c) -> "$f{ ${elements.joinToString("; ", transform = ::names)} } $c" }
        "{ ${head.joinToString("; ", transform = ::names)} }$bound :- ${(listOfNotNull("d(G)".takeIf { global }) + body).joinToString(", ")}."
    }
}

private fun sortAtoms(answerSet: String): String = answerSet.split(' ').filter { it.isNotEmpty() }.sorted().joinToString(" ")
