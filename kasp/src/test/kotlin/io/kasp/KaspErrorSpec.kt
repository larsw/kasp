package io.kasp

import arrow.core.raise.either
import arrow.core.NonEmptyList
import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.jdbcDataSource
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.shouldNotBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldStartWith
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.types.shouldBeSameInstanceAs
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.filter
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.orNull
import io.kotest.property.arbitrary.pattern
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll
import java.sql.SQLException

private val details: Arb<String> = Arb.string(0..12, Codepoint.printableAscii())

/** Symbolic constants (never integers), for terms that must not be numbers. */
private val symbols: Arb<String> = Arb.pattern("[a-z][a-z0-9_]{0,5}").filter { it != "not" }

private val simpleErrors: Arb<KaspError> = Arb.choice(
    Arb.bind(Arb.int(1..1000), Arb.int(1..200), details, KaspError::ParseError),
    Arb.bind(details, Arb.set(Arb.of("X", "Y", "Z", "_V"), 1..3), KaspError::UnsafeRule),
    Arb.bind(details, Arb.int(0..9), Arb.int(0..9), details, KaspError::ArityMismatch),
    Arb.bind(details, details, Arb.list(details, 0..3), KaspError::UnknownColumn),
    details.map(KaspError::UnknownSchema),
    Arb.bind(details, details, KaspError::MappingError),
    Arb.bind(details, details, details, KaspError::ConversionError),
    details.map(KaspError::GroundingError),
    Arb.bind(details, details.map(::SQLException).orNull(0.5), KaspError::DatabaseError),
)

/** Every kind of error, including [KaspError.Many] (one level deep, as the library reports them). */
private val errors: Arb<KaspError> = Arb.choice(
    simpleErrors,
    Arb.list(simpleErrors, 2..4).map { KaspError.Many(NonEmptyList(it.first(), it.drop(1))) },
)

/** The parts each error's message is built from, taken apart by destructuring. */
private fun parts(e: KaspError): List<String> = when (e) {
    is KaspError.ParseError -> e.let { (line, column, detail) -> listOf("$line:$column", detail) }
    is KaspError.UnsafeRule -> e.let { (rule, variables) -> listOf(rule, variables.sorted().joinToString()) }
    is KaspError.ArityMismatch -> e.let { (predicate, expected, actual, context) -> listOf("'$predicate'", "arity $expected", "arity $actual", context) }
    is KaspError.UnknownColumn -> e.let { (predicate, column, known) -> listOf("'$predicate'", "'$column'", known.joinToString()) }
    is KaspError.UnknownSchema -> e.let { (predicate) -> listOf("'$predicate'") }
    is KaspError.MappingError -> e.let { (type, detail) -> listOf(type, detail) }
    is KaspError.ConversionError -> e.let { (term, target, detail) -> listOf(term, target, detail) }
    is KaspError.GroundingError -> e.let { (detail) -> listOf(detail) }
    is KaspError.DatabaseError -> e.let { (detail, _) -> listOf(detail) }
    is KaspError.Many -> e.let { (errors) -> errors.map { it.message } }
}

/** A field-by-field copy via the data class `copy`. */
private fun copyOf(e: KaspError): KaspError = when (e) {
    is KaspError.ParseError -> e.copy()
    is KaspError.UnsafeRule -> e.copy()
    is KaspError.ArityMismatch -> e.copy()
    is KaspError.UnknownColumn -> e.copy()
    is KaspError.UnknownSchema -> e.copy()
    is KaspError.MappingError -> e.copy()
    is KaspError.ConversionError -> e.copy()
    is KaspError.GroundingError -> e.copy()
    is KaspError.DatabaseError -> e.copy()
    is KaspError.Many -> e.copy()
}

internal class KaspErrorSpec : FunSpec({

    // ------------------------------------------------------------------------------------------
    // The error values themselves
    // ------------------------------------------------------------------------------------------

    test("every error's message contains the details it was built from") {
        checkAll(2000, errors) { e ->
            withClue(e) { parts(e).forEach { e.message shouldContain it } }
        }
    }

    test("errors are values: equal copies, equal hash codes, a readable toString") {
        checkAll(2000, errors) { e ->
            val copy = copyOf(e)
            copy shouldBe e
            copy.hashCode() shouldBe e.hashCode()
            e.toString() shouldStartWith e::class.simpleName!!
        }
    }

    test("different errors are not equal") {
        checkAll(2000, errors, errors) { a, b ->
            if (a.message != b.message) a shouldNotBe b
        }
    }

    test("KaspException carries the error and its message") {
        checkAll(500, errors) { e ->
            val thrown = shouldThrow<KaspException> { throw KaspException(e) }
            thrown.error shouldBeSameInstanceAs e
            thrown.message shouldBe e.message
        }
    }

    // ------------------------------------------------------------------------------------------
    // Errors the library raises, with the messages users see
    // ------------------------------------------------------------------------------------------

    test("syntax errors give the position and what was found there") {
        listOf(
            "p(a) :- $." to "parse error at 1:9: unexpected character '$'",
            "p(\"\\q\")." to "parse error at 1:6: unknown escape '\\q'",
            "h :- 1 < 2 #count{X : p(X)}." to "parse error at 1:12: expected an aggregate function",
            "p(#foo)." to "parse error at 1:3: unexpected directive #foo",
            "p(:-)." to "parse error at 1:3: expected a term but found ':-'",
        ).forEach { (text, message) ->
            withClue(text) { either { Kasp.parse(text) }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>().message shouldBe message }
        }
    }

    test("intervals in a rule body are a grounding error") {
        checkAll(200, Arb.int(-5..5), Arb.int(-5..5)) { a, b ->
            val e = either { Kasp.solve("p(1). h :- p($a..$b).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
            e.message shouldStartWith "grounding error: intervals are only allowed in heads and assignments"
        }
    }

    test("aggregates in a rule body need a comparison, and cannot be nested") {
        either { Kasp.solve("p(1). h :- #count{X : p(X)}.") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
            .message shouldContain "aggregate without comparison"
        // The parser rejects nested aggregates in text; the grounder rejects them in programs built as syntax trees.
        either { Kasp.solve("p(1). h :- #count{X : p(X), #count{Y : p(Y)} > 0} > 0.") }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.ParseError>().message shouldContain "nested aggregates"
        val rule = kasp { Kasp.parse("h :- #count{X : p(X)} > 0.") }.statements.single() as Rule
        val outer = rule.body.single() as AggregateLiteral
        val element = outer.aggregate.elements.single()
        val nested = rule.copy(
            body = listOf(outer.copy(aggregate = outer.aggregate.copy(elements = listOf(element.copy(condition = element.condition + outer))))),
        )
        either { Kasp.solve(Program(listOf(nested))) }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
            .message shouldContain "nested aggregates are not supported"
    }

    test("recursion through a non-convex aggregate is a grounding error") {
        checkAll(100, Arb.int(0..3)) { bound ->
            // The count ranges over 0..5: != is not convex strictly inside the range (1..4).
            val inside = bound + 1
            val e = either { Kasp.solve("q(1..5). p(X) :- q(X), #count{Y : p(Y)} != $inside.") }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.GroundingError>()
            e.detail shouldBe "recursive aggregate with '!=' is not supported (it is not convex): p(X) :- q(X), #count{Y:p(Y)}!=$inside."
            val sum = either { Kasp.solve("q(1). p(X) :- q(X), #sum{-1,Y : p(Y)} >= ${bound - 3}.") }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.GroundingError>()
            sum.detail shouldStartWith "recursive #sum with a negative weight is not supported (it is not monotone): p(X) :- q(X)"
        }
    }

    test("weights and levels of weak constraints must be integers") {
        checkAll(200, symbols, Arb.long(-9L..9L)) { s, n ->
            either { Kasp.solve("p($s). :~ p(X). [X@$n]") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
                .detail shouldContain "weight of weak constraint is not an integer"
            either { Kasp.solve("p($s). :~ p(X). [$n@X]") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
                .detail shouldContain "level of weak constraint is not an integer"
            kasp { Kasp.solve("p($n). :~ p(X). [X@$n]") }
            // The same holds when the body is not certain to hold.
            either { Kasp.solve("{p($s)}. :~ p(X). [X@$n]") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
                .detail shouldContain "weight of weak constraint is not an integer"
            either { Kasp.solve("{p($s)}. :~ p(X). [$n@X]") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
                .detail shouldContain "level of weak constraint is not an integer"
        }
    }

    test("a #sum assignment over too many guessed atoms is a grounding error") {
        // 2^18 subsets with distinct sums: more than the grounder enumerates for an assignment.
        either { Kasp.solve("{a(0..17)}. s(N) :- N = #sum{2**X,X : a(X)}.") }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.GroundingError>().detail shouldBe "too many possible values for #sum assignment"
    }

    test("#min and #max can only be compared with integers, #inf and #sup") {
        checkAll(200, Arb.of("#min", "#max"), symbols) { fn, s ->
            val e = either { Kasp.solve("{p(1..3)}. h :- $fn{X : p(X)} < $s.") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
            e.message shouldBe "grounding error: unsupported comparison of $fn with non-integer $s"
            kasp { Kasp.solve("{p(1..3)}. h :- $fn{X : p(X)} < #sup.") }
        }
    }

    test("a term that does not fit the requested type is a conversion error") {
        checkAll(200, symbols) { s ->
            val answer = kasp { Kasp.solve("p($s).").single() }
            val e = either { answer.objects<Int>("p") }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.ConversionError>()
            e.message shouldBe "cannot convert term $s to Int: incompatible term"
        }
    }

    test("a failing SQL statement is a database error that keeps the driver's exception") {
        val db = jdbcDataSource("jdbc:h2:mem:kasp_errors;DB_CLOSE_DELAY=-1")
        checkAll(50, symbols) { table ->
            val e = either { aspModule { fromQuery(db, "SELECT * FROM missing_$table", "p") }.solve() }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.DatabaseError>()
            e.cause.shouldBeInstanceOf<SQLException>()
            e.message shouldStartWith "database error: "
            e.message shouldContain "MISSING_${table.uppercase()}"
        }
    }

    test("APIs that throw use KaspException with the error inside") {
        shouldThrow<KaspException> { term(Any()) }.error.shouldBeInstanceOf<KaspError.MappingError>()
            .message shouldContain "not a basic type"
        val answer = kasp { Kasp.solve("p(1).") }.single()
        shouldThrow<KaspException> { "p(" in answer }.error.shouldBeInstanceOf<KaspError.ParseError>()
        shouldThrow<KaspException> { "p(X)" in answer }.error.shouldBeInstanceOf<KaspError.ConversionError>()
            .message shouldContain "not a single ground atom"
        shouldThrow<KaspException> { kasp { Kasp.parse("p(") } }.error.shouldBeInstanceOf<KaspError.ParseError>()
        kasp { Kasp.parse("p.") }.statements.size shouldBe 1
    }
})
