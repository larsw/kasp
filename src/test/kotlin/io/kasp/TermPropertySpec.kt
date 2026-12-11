package io.kasp

import io.kasp.syntax.ArithOp
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder
import io.kasp.syntax.parseTerm
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeLessThanOrEqual
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.constant
import io.kotest.property.arbitrary.enum
import io.kotest.property.arbitrary.filter
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.string
import io.kotest.property.arbitrary.pattern
import io.kotest.property.checkAll
import java.math.BigInteger
import kotlin.math.sign

/** Laws of ground terms: rendering, parsing, ordering and arithmetic. */
internal class TermPropertySpec : FunSpec({

    test("rendering a ground term and parsing it back gives the same term") {
        checkAll(1000, groundTerms) { t ->
            parseTerm(t.toString()).shouldBeRight() shouldBe t
        }
    }

    test("every integer survives rendering and parsing") {
        checkAll(1000, Arb.long()) { n ->
            parseTerm(Term.Num(n).toString()).shouldBeRight() shouldBe Term.Num(n)
        }
    }

    test("fromText maps integers to numbers and always yields a term that re-parses to itself") {
        checkAll(1000, Arb.long()) { n -> Term.fromText(n.toString()) shouldBe Term.Num(n) }
        checkAll(1000, text) { s ->
            val t = Term.fromText(s)
            parseTerm(t.toString()).shouldBeRight() shouldBe t
        }
    }

    test("TermOrder is antisymmetric and consistent with equals") {
        checkAll(1000, groundTerms, groundTerms) { a, b ->
            TermOrder.compare(a, b).sign shouldBe -TermOrder.compare(b, a).sign
            (TermOrder.compare(a, b) == 0) shouldBe (a == b)
        }
    }

    test("TermOrder is transitive: a sorted list is ordered pairwise") {
        checkAll(300, Arb.list(groundTerms, 2..12)) { terms ->
            val sorted = terms.sortedWith(TermOrder)
            for (i in sorted.indices) for (j in i + 1 until sorted.size) {
                withClue("${sorted[i]} vs ${sorted[j]}") { TermOrder.compare(sorted[i], sorted[j]) shouldBeLessThanOrEqual 0 }
            }
        }
    }

    test("#inf and #sup bound every other ground term") {
        checkAll(1000, groundTerms.filter { it != Term.Inf && it != Term.Sup }) { t ->
            TermOrder.compare(Term.Inf, t) shouldBe -1
            TermOrder.compare(t, Term.Sup) shouldBe -1
        }
    }

    test("arithmetic agrees with exact integer arithmetic whenever the exact result is a Long") {
        val ops = Arb.enum<ArithOp>().filter { it != ArithOp.POW }
        checkAll(2000, ops, Arb.long(), Arb.long()) { op, a, b ->
            val x = BigInteger.valueOf(a)
            val y = BigInteger.valueOf(b)
            val exact = when (op) {
                ArithOp.PLUS -> x + y
                ArithOp.MINUS -> x - y
                ArithOp.TIMES -> x * y
                ArithOp.DIV -> if (b == 0L) null else x / y
                ArithOp.MOD -> if (b == 0L) null else x.rem(y)
                ArithOp.POW -> error("excluded")
            }
            if (exact == null) op.apply(a, b) shouldBe null
            else if (exact.bitLength() < 64) op.apply(a, b) shouldBe exact.toLong()
        }
    }

    test("exponentiation agrees with exact arithmetic, for any exponent") {
        checkAll(2000, Arb.long(-12L..12L), Arb.choice(Arb.long(0L..70L), Arb.long(0L..Long.MAX_VALUE))) { a, b ->
            val exact = if (a in -1L..1L) {
                // |a| <= 1: the exact power is computable for any exponent.
                BigInteger.valueOf(if (a == -1L && b % 2 == 0L) 1 else if (b == 0L) 1 else a)
            } else if (b <= 70) {
                BigInteger.valueOf(a).pow(b.toInt())
            } else {
                null
            }
            if (exact != null && exact.bitLength() < 64) {
                withClue("$a ** $b") { ArithOp.POW.apply(a, b) shouldBe exact.toLong() }
            }
        }
        checkAll(200, Arb.long(), Arb.long(Long.MIN_VALUE..-1L)) { a, b -> ArithOp.POW.apply(a, b) shouldBe null }
    }
})

private val symbols: Arb<String> = Arb.pattern("[a-z][A-Za-z0-9_]{0,5}").filter(Term::isSymbol)

/** Strings with the characters that need escaping, non-ASCII and supplementary characters. */
private val text: Arb<String> = Arb.string(
    0..10,
    Arb.choice(
        Codepoint.printableAscii(),
        Arb.of("\"\\\n\t\r é€😀".codePoints().toArray().map(::Codepoint)),
    ),
)

private val leaves: Arb<Term> = Arb.choice(
    Arb.long().map(Term::Num),
    Arb.int(-5..5).map { Term.Num(it.toLong()) },
    symbols.map(Term::Sym),
    text.map(Term::Str),
    Arb.constant(Term.Inf),
    Arb.constant(Term.Sup),
)

private fun groundTerms(depth: Int): Arb<Term> = if (depth == 0) {
    leaves
} else {
    val sub = groundTerms(depth - 1)
    Arb.choice(
        leaves,
        Arb.bind(symbols, Arb.list(sub, 1..3)) { name, args -> Term.Fn(name, args) },
        Arb.list(sub, 0..3).map { Term.Fn("", it) },
    )
}

/** Ground terms nested up to three levels deep (`f(a)` with no arguments is not a term: `f()` is `f`). */
private val groundTerms: Arb<Term> = groundTerms(3)
