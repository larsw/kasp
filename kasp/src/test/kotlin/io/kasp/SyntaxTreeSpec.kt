package io.kasp

import io.kasp.syntax.AggFunction
import io.kasp.syntax.Aggregate
import io.kasp.syntax.AggregateElement
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Signature
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.booleans.shouldBeFalse
import io.kotest.matchers.booleans.shouldBeTrue
import io.kotest.matchers.shouldBe

/** Programs built as Kotlin values instead of parsed from text. */
internal class SyntaxTreeSpec : FunSpec({

    val x = Term.Var("X")

    test("programs are combined with +, and solved together with extra facts") {
        val facts = kasp { Kasp.parse("p(1).") }
        val rules = Program(listOf(Rule(Disjunction(listOf(Atom("q", x))), listOf(AtomLiteral(Atom("p", x))))))
        val program = facts + rules
        program.statements.map { (it as Rule).isFact } shouldBe listOf(true, false)
        val answer = kasp { Kasp.solve(program, facts = listOf(Atom("p", Term.of(2)))) }.single()
        (Atom("q", Term.of(1)) in answer).shouldBeTrue()
        (Atom("q", Term.of(2)) in answer).shouldBeTrue()
        (Atom("q", Term.of(3)) in answer).shouldBeFalse()
    }

    test("statements render in ASP syntax, with the ASP-Core-2 defaults") {
        ShowDirective(null).toString() shouldBe "#show."
        ShowDirective(Signature("p", 1)).toString() shouldBe "#show p/1."
        WeakConstraint(listOf(AtomLiteral(Atom("p", x))), x).toString() shouldBe ":~ p(X). [X@0]"
        Aggregate(AggFunction.COUNT, listOf(AggregateElement(listOf(x), listOf(AtomLiteral(Atom("p", x)))))).toString() shouldBe
            "#count{X:p(X)}"
    }

    test("relations name their predicate and type") {
        relation<Colored>("col").toString() shouldBe "Relation(col: io.kasp.Colored)"
    }
})
