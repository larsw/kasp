package io.kasp

import io.kasp.syntax.CmpOp
import io.kasp.syntax.TermOrder
import io.kasp.syntax.parseTerm
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * The order of ground terms in comparisons and in `#min` and `#max` (issue #28). [ORDER] was
 * recorded with clingo 5.6.2, and so were the answer sets of the programs given as text; the tests
 * that try every bound and operator compute theirs from [ORDER]. Random programs are in [OracleSpec].
 */
internal class TermWeightsSpec : FunSpec({

    test("ground terms are ordered as in clingo: integers, constants, strings, functions by arity, name and arguments") {
        val order = ORDER.map { kasp { parseTerm(it) } }
        order.reversed().sortedWith(TermOrder) shouldBe order
        // Comparison literals, all pairs: one atom for each that holds.
        val text = ORDER.indices.joinToString("\n") { "t($it,${ORDER[it]})." } +
            CmpOp.entries.joinToString("") { "\nh(${it.ordinal},I,J) :- t(I,X), t(J,Y), X ${it.symbol} Y." } + "\n#show h/3."
        val expected = CmpOp.entries.flatMap { op ->
            ORDER.indices.flatMap { i -> ORDER.indices.filter { j -> op.holds(i.compareTo(j)) }.map { j -> "h(${op.ordinal},$i,$j)" } }
        }
        answers(text).single().split(" ").toSet() shouldBe expected.toSet()
    }

    test("strings are ordered by code points, as in clingo, not by UTF-16 units") {
        // U+FF5E is below U+1F600, whose first UTF-16 unit is U+D83D.
        answers("a :- \"\uFF5E\" < \"\uD83D\uDE00\". m(X) :- X = #max{ \"\uFF5E\"; \"\uD83D\uDE00\"; \"z\" }.") shouldBe
            setOf("a m(\"\uD83D\uDE00\")")
    }

    // Weights of three types, and of #inf and #sup; the operators are tried with every term of ORDER as bound.
    for (fn in listOf("#min", "#max")) for (weights in listOf(listOf("a", "\"a\"", "f(a)"), listOf("#inf", "7", "#sup"))) {
        /** The place in [ORDER] of the aggregate's value over [subset]: #sup for an empty #min, #inf for an empty #max. */
        fun value(subset: List<String>): Int = subset.map(ORDER::indexOf).let {
            if (fn == "#min") it.minOrNull() ?: ORDER.lastIndex else it.maxOrNull() ?: 0
        }
        val rules = CmpOp.entries.joinToString("\n") { op ->
            ORDER.indices.joinToString(" ") { "h(${op.ordinal},$it) :- $fn{ Y : q(Y) } ${op.symbol} ${ORDER[it]}." }
        }
        fun expected(subset: List<String>) = (
            subset.map { "q($it)" } + CmpOp.entries.flatMap { op ->
                ORDER.indices.filter { op.holds(value(subset).compareTo(it)) }.map { "h(${op.ordinal},$it)" }
            }
            ).sorted().joinToString(" ")
        val subsets = weights.fold(listOf(emptyList<String>())) { acc, w -> acc + acc.map { it + w } }

        test("$fn over $weights compares with every term under every operator") {
            // Undecided: the solver's encoding.
            answers("{${weights.joinToString("; ") { "q($it)" }}}.\n$rules") shouldBe subsets.map(::expected).toSet()
            // Decided while grounding.
            for (subset in subsets) answers(subset.joinToString(" ") { "q($it)." } + "\n$rules") shouldBe setOf(expected(subset))
        }

        test("a recursive $fn over $weights compares with every term") {
            // The last weight holds only with the aggregate: without support from the others, that loop is unfounded.
            val (first, second, last) = weights
            for (op in CmpOp.entries - CmpOp.NE) for (bound in ORDER.indices) {
                val text = "{q($first); q($second)}. q($last) :- a. a :- $fn{ Y : q(Y) } ${op.symbol} ${ORDER[bound]}."
                val expected = subsets.filter { last !in it }.mapNotNull { s ->
                    when {
                        !op.holds(value(s).compareTo(bound)) -> s.map { "q($it)" }
                        op.holds(value(s + last).compareTo(bound)) -> (s + last).map { "q($it)" } + "a"
                        else -> null
                    }?.sorted()?.joinToString(" ")
                }
                withClue(text) { answers(text) shouldBe expected.toSet() }
            }
        }
    }

    test("assignments, guards on either side, negation and empty sets take every term (expected: clingo 5.6.2)") {
        val programs = mapOf(
            "q(1). {q(f(1))}. a :- #max{ Y : q(Y) } <= 3." to setOf("a q(1)", "q(1) q(f(1))"),
            "q(#inf). p :- #min{ 7; A : q(A) } < 0." to setOf("p q(#inf)"),
            "q(1;a;\"a\";f(1)). m(X,Y) :- X = #min{ Z : q(Z) }, Y = #max{ Z : q(Z) }." to
                setOf("m(1,f(1)) q(\"a\") q(1) q(a) q(f(1))"),
            "{q(\"s\"); q(f(1))}. q(c). m(X) :- X = #max{ Y : q(Y) }." to
                setOf("m(\"s\") q(\"s\") q(c)", "m(c) q(c)", "m(f(1)) q(\"s\") q(c) q(f(1))", "m(f(1)) q(c) q(f(1))"),
            "{q(\"s\"); q(f(1))}. m(X) :- #min{ Y : q(Y) } = X." to
                setOf("m(\"s\") q(\"s\")", "m(\"s\") q(\"s\") q(f(1))", "m(#sup)", "m(f(1)) q(f(1))"),
            "{q(#inf); q(#sup)}. a :- #max{ X : q(X) } = #inf. b :- #min{ X : q(X) } != #sup. c :- #max{ X : q(X) } >= #sup." to
                setOf("a", "a b q(#inf)", "b c q(#inf) q(#sup)", "c q(#sup)"),
            "{q(1); q(b); q(f(1))}. a :- a < #max{ X : q(X) } <= \"z\"." to
                setOf("", "a q(1) q(b)", "a q(b)", "q(1)", "q(1) q(b) q(f(1))", "q(1) q(f(1))", "q(b) q(f(1))", "q(f(1))"),
            "a :- \"s\" > #min{ X : q(X) } >= b. {q(a); q(c); q((1,2))}." to
                setOf("", "a q((1,2)) q(c)", "a q(c)", "q((1,2))", "q((1,2)) q(a)", "q((1,2)) q(a) q(c)", "q(a)", "q(a) q(c)"),
            "{q(f(1))}. d(1;a). p(X) :- d(X), not #max{ 1; Y : q(Y) } > X." to setOf("d(1) d(a) p(1) p(a)", "d(1) d(a) q(f(1))"),
            "{q(a)}. p(f(X)) :- X = #max{ Y : q(Y); \"s\" : p(f(a)) }." to setOf("p(f(#inf))"),
            "{q(a); q(\"s\")}. q(f(1)) :- #min{ Y : q(Y) } <= \"s\". p(X) :- X = #max{ Y : q(Y) }, X != f(1)." to
                setOf("p(#inf)", "q(\"s\") q(a) q(f(1))", "q(\"s\") q(f(1))", "q(a) q(f(1))"),
            "q(X) :- X = #max{ A : r(A) }, X < #min{ 7; A : q(A) }." to setOf(),
            "{a}. p :- #min{ } = #sup, #max{ } < a, #max{ b : a } <= b." to setOf("a p", "p"),
            "q(1;a;#sup). p(X,Y) :- X = #sum{ Z : q(Z) }, Y = #count{ Z : q(Z) }." to setOf("p(1,3) q(#sup) q(1) q(a)"),
            "{q(2); q(a); q(#sup)}. p(X) :- X = #sum{ Z : q(Z) }, #count{ Z : q(Z) } > 1." to
                setOf("", "p(0) q(#sup) q(a)", "p(2) q(#sup) q(2)", "p(2) q(#sup) q(2) q(a)", "p(2) q(2) q(a)", "q(#sup)", "q(2)", "q(a)"),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
    }
})

/** Ground terms in ascending order, as clingo 5.6.2 sorts them. */
private val ORDER: List<String> = listOf(
    "#inf", "-3", "7", "()", "a", "aB", "a_", "ab", "b", "\"\"", "\"10\"", "\"9\"", "\"a\"", "\"b\"", "(1,)", "f(1)", "f(a)", "f(\"a\")", "f(f(1))",
    "g(0)", "(1,2)", "aa(1,2)", "f(1,0)", "(a,b,c)", "#sup",
)
