package io.kasp

import io.kasp.syntax.AggFunction
import io.kasp.syntax.Aggregate
import io.kasp.syntax.AggregateElement
import io.kasp.syntax.AggregateLiteral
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
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/** From the review of issue #31. */
internal class Review31Spec : FunSpec({

    fun sorted(text: String) = text.split(' ').filter { it.isNotEmpty() }.sorted().joinToString(" ")

    test("two renamed variables keep different names (a program built from objects)") {
        // { p(A,B) : q(A), q(B) } :- #count{ A,B : r(A), r(B) } = 4.  Y and Y# are both renamed, to Y##.
        fun solutions(a: String, b: String): Set<String> {
            fun atom(p: String, vararg vars: String) = Atom(p, vars.map { Term.Var(it) })
            fun fact(p: String, n: Long) = Rule(Disjunction(listOf(Atom(p, listOf(Term.Num(n))))))
            val element = AggregateElement(listOf(Term.Var(a), Term.Var(b)), listOf(AtomLiteral(atom("r", a)), AtomLiteral(atom("r", b))))
            val count = Aggregate(AggFunction.COUNT, listOf(element), upper = Guard(CmpOp.EQ, Term.Num(4)))
            val head = Choice(listOf(ChoiceElement(atom("p", a, b), listOf(AtomLiteral(atom("q", a)), AtomLiteral(atom("q", b))))))
            val program = Program(listOf(Rule(head, listOf(AggregateLiteral(count))), fact("q", 1), fact("r", 1), fact("r", 2)))
            return kasp { Kasp.solve(program).map { sorted(it.toString()) }.toSet() }
        }
        solutions("Y", "Z") shouldBe setOf("q(1) r(1) r(2)", "p(1,1) q(1) r(1) r(2)")
        solutions("Y", "Y#") shouldBe solutions("Y", "Z")
    }
})
