package io.kasp

import arrow.core.raise.either
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kasp.ground.LinearSolving
import io.kasp.syntax.parseProgram

/**
 * A variable that only occurs in a sum or difference whose only variable it is (`d(X-1)`,
 * `Y = X+1`) is solved for, as gringo does (see LinearSolving). Before the #26 fix, kasp accepted
 * such rules only when an aggregate compared with `=` to the variable took it for an assignment,
 * wrongly when the variable also occurs in its elements; otherwise it rejected them as unsafe.
 */
internal class LinearSolvingSpec : FunSpec({

    /** The answer sets with only their p and r atoms, sorted. */
    fun shown(text: String): Set<String> =
        answers(text).mapTo(HashSet()) { a -> a.split(' ').filter { it.startsWith("p(") || it.startsWith("r(") }.sorted().joinToString(" ") }

    test("a variable in a sum or difference with constants is solved for, as gringo does") {
        // Expected answer sets: clingo 5.6.2's, with only the p and r atoms (separated by |).
        val programs = mapOf(
            // From the #26 review: accepted on main only through the wrong assignment.
            "p(X) :- d(X-1), X = #count{a:q(X)}. d(0). q(1)." to "p(1)",
            "p(X) :- d(Y), Y = X+1, X = #count{a:q(X)}. d(2). q(1)." to "p(1)",
            "p(X) :- d(X;X+1), X = #count{a:q(X)}. d(2). q(1)." to "p(1)",
            // Positive literals: a value that is not an integer gives no X.
            "p(X) :- d(X+1). d(1..3). d(a). d(f(1)). d(\"s\")." to "p(0) p(1) p(2)",
            "p(X) :- d(3-X). d(1..3). d(a)." to "p(0) p(1) p(2)",
            "p(X) :- d((X+1)-2, 5-X). d(0,4). d(1,3). d(1,4). d(a,b)." to "p(1) p(2)",
            "p(X) :- d(f(X-1), g(X)). d(f(1), g(2)). d(f(1), g(1)). d(f(a), g(a))." to "p(2)",
            // Equalities whose other side is bound.
            "p(X) :- d(Y), Y-1 = 5-X. d(1..3). d(c)." to "p(3) p(4) p(5)",
            "p(X) :- X+1 = Y+2, d(Y). d(1;a)." to "p(2)",
            // The = guard of an aggregate whose elements do not contain X: the aggregate assigns it.
            "p(X) :- X-1 = #count{ A : q(A) }. q(1..2)." to "p(3)",
            "p(X) :- #max{ A : q(A) } = X+1. q(1;4)." to "p(3)",
            "p(X) :- 5-X = #sum{ A : q(A) }, X > 2. {q(1..3)}." to "|p(3)|p(4)|p(5)",
            // Choice rules, constraints and an aggregate beside.
            "{p(X)} :- d(X+1), not q(X). q(1). d(1..3)." to "|p(0)|p(0) p(2)|p(2)",
            ":- d(X+1), not q(X). {q(0..2)}. d(1..3)." to "",
            "p(X) :- d(Y), Y = 2-X, X = #sum{ X : q(X); 1,a : r(X) }. d(0..3). q(1). {r(1..2)}." to
                "p(0) p(1)|p(0) p(1) r(2)|p(0) r(1)|p(0) r(1) r(2)",
        )
        for ((text, expected) in programs) withClue(text) {
            shown(text) shouldBe expected.split('|').toSet()
        }
    }

    test("a variable is solved for at one occurrence, and its other occurrences are tests, as in gringo") {
        fun solved(rule: String, unbound: Set<String>): String = kasp { parseProgram(rule) }.statements.single()
            .let { st -> LinearSolving.solve(st, unbound).getOrNull()?.toString() ?: "unchanged" }
        // An equality whose other side is bound first (it adds no variable), then a positive literal.
        solved("p(X) :- d(X+1), d(X+2).", setOf("X")) shouldBe "p(X) :- d(#V1), X=(#V1-1), d((X+2))."
        solved("p(X) :- d(X+1), e(Y), Y = X+1, d(X+2).", setOf("X")) shouldBe "p(X) :- d((X+1)), e(Y), X=(Y-1), d((X+2))."
        solved("p(X) :- d(X+1, X-1).", setOf("X")) shouldBe "p(X) :- d(#V1,(X-1)), X=(#V1-1)."
        // Clingo 5.6.2's answer set, with only the p and r atoms.
        shown("p(X) :- d(X+1), d(X+2). d(1..4). r(X) :- e(Y), Y = X+1, d(X-1). e(2..5).") shouldBe setOf("p(0) p(1) p(2) r(2) r(3) r(4)")
    }

    test("terms that gringo does not solve, or that have another unbound variable, stay unsafe") {
        for ((rule, facts) in listOf(
            "p(X) :- d(X*2)." to "d(1..4).",
            "p(X) :- d(X+Y), e(Y)." to "d(1..5). e(1..2).",
            "p(X) :- d(X+Y), e(X-Y)." to "d(1..4). e(0..2).",
            "p(X) :- d(Y), 10 = (X+Y)-2." to "d(1..3).",
            "p(X) :- not d(X+1)." to "d(1).",
            "p(X) :- #count{ a : d(X+1) } = 1." to "d(1).",
            // X occurs in the elements: it is global there, and the aggregate cannot assign it.
            "p(X) :- X+1 = #count{ a : d(X) }." to "d(1).",
        )) withClue(rule) {
            val error = either { Kasp.solve("$rule $facts").toList() }.leftOrNull().shouldBeInstanceOf<KaspError.UnsafeRule>()
            ("X" in error.variables) shouldBe true
            // The rule as written, not as solved.
            error.rule shouldBe kasp { parseProgram(rule) }.statements.single().toString()
            // X is in arithmetic, or in the elements of an aggregate compared with it by =.
            error.message shouldContain "(X+c and X-c are solved for X)"
        }
    }

    test("the message says what binds a variable only if the unsafe variable is in arithmetic or an aggregate's elements") {
        fun message(text: String) = either { Kasp.solve(text).toList() }.leftOrNull().shouldBeInstanceOf<KaspError.UnsafeRule>().message
        message("p(X) :- #count{ X : q(X) } = X. q(1).") shouldContain "if X does not occur in its elements"
        // Scoping: the variable of a choice element bound only by its condition, of an aggregate's
        // elements, or only in a negative literal (gringo accepts the first, not the others).
        for (text in listOf("{ p(A,W) : n(A) } :- W = #max{ A : n(A) }, q. n(1). q.", "p(X) :- not q(X). q(1).", "p(Y) :- #count{ X : q(X) } > 0. q(1).")) {
            withClue(text) { message(text) shouldNotContain "is bound by" }
        }
        message("p(X) :- not q(X). q(1).") shouldBe "unsafe variable(s) X in rule: p(X) :- not q(X)."
    }
})

