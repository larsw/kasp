package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.types.shouldBeInstanceOf

/** Review of issue #33: messages must not have the test that the rewriting adds for an arithmetic bound. */
internal class Review33Spec : FunSpec({

    test("the message for an unsafe choice rule does not show the test added for its bound") {
        for (program in listOf("d(1). {a(Z)} X+1 :- d(X).", "{a} X+1 :- not d(X). d(1).")) {
            withClue(program) { either { Kasp.solve(program) }.shouldBeLeft().message shouldNotContain "(X+1)<=(X+1)" }
        }
    }

    test("an unbound variable in a bound is reported once, also if an aggregate in the body has a local variable of that name") {
        either { Kasp.solve("d(1). {a} Y+1 :- #count{Y : d(Y)} >= 1.") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
    }

    // Passing: nothing of the rewriting is in the answer sets, also with facts given as objects.
    test("facts given apart from the program drop the same instances, and no auxiliary atom is shown") {
        kasp {
            val facts = listOf(0, 1).map { Atom("d", Term.of(it)) }
            val program = parseProgram("{a; b} 2/X :- d(X). p(X) | q(1/X) :- d(X), not r(_, X).")
            for (threads in 1..2) {
                val sets = Kasp.solve(program, facts, SolveOptions(groundingThreads = threads)).toList()
                sets.size shouldBe 8
                sets.flatMap { it.atoms }.filter { it.predicate.startsWith("_") || it.toString() == "p(0)" }.shouldBeEmpty()
            }
        }
    }
})
