package io.kasp

import arrow.core.Option
import arrow.core.raise.either
import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspId
import io.kasp.mapping.AspPredicate
import io.kasp.mapping.BuiltinCodecs
import io.kasp.mapping.TermCodec
import io.kasp.syntax.Term
import io.kasp.syntax.parseTerm
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeNone
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.collections.shouldNotContainAnyOf
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.bigDecimal
import io.kotest.property.arbitrary.bigInt
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.byte
import io.kotest.property.arbitrary.char
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.double
import io.kotest.property.arbitrary.filterNot
import io.kotest.property.arbitrary.float
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.localDate
import io.kotest.property.arbitrary.localDateTime
import io.kotest.property.arbitrary.localTime
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.orNull
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.short
import io.kotest.property.arbitrary.string
import io.kotest.property.arbitrary.uuid
import io.kotest.property.checkAll
import java.math.BigDecimal
import java.math.BigInteger
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.LocalTime
import java.util.UUID
import kotlin.reflect.KClass

// An entity graph: staff refer to their department and (optionally) to another staff member,
// and carry a set association and a map association.
@AspPredicate("dept")
internal data class Dept(@AspId val code: String, val name: String)

@AspPredicate("staff")
internal data class Staff(
    @AspId val id: Int,
    val name: String,
    val dept: Dept,
    val mentor: Staff?,
    @AspAssociation("skill") val skills: Set<String>,
    @AspAssociation("rating") val ratings: Map<String, Int>,
)

internal data class KeyValue(val key: String, val value: Int)

// Entities with each kind of generated identifier.
@AspPredicate("ent_int") internal data class IntEntity(@AspId val id: Int, val label: String)
@AspPredicate("ent_short") internal data class ShortEntity(@AspId val id: Short, val label: String)
@AspPredicate("ent_byte") internal data class ByteEntity(@AspId val id: Byte, val label: String)
@AspPredicate("ent_str") internal data class StringEntity(@AspId val id: String, val label: String)

// Two entities referring to each other: such a cycle can exist in facts but not in immutable objects.
@AspPredicate("cyc_a") internal data class CycA(@AspId val id: Int, val b: CycB)
@AspPredicate("cyc_b") internal data class CycB(@AspId val id: Int, val a: CycA?)

/**
 * Strings in mapped values. `null` and `generatedvalue` are left out: as symbols they denote a
 * null value and an identifier to generate, so these two strings cannot round-trip by design.
 */
private val strings: Arb<String> = Arb.choice(
    Arb.string(0..8, Arb.choice(Codepoint.printableAscii(), Arb.of(listOf('"', '\\', '\n', 'é').map { Codepoint(it.code) }))),
    Arb.of("rome", "42", "-7", "007", "", "not", "Rome", "a b"),
).filterNot { it == "null" || it == "generatedvalue" }

private val depts: Arb<Dept> = Arb.bind(strings, strings, ::Dept)

/**
 * Staff lists with unique ids, where a mentor is a staff member listed earlier. Department codes
 * are unique too: two different objects with the same key would be one entity.
 */
private val staffLists: Arb<List<Staff>> = arbitrary {
    val ds = Arb.list(depts, 1..3).bind().distinctBy { it.code }
    val staff = ArrayList<Staff>()
    for (id in Arb.set(Arb.int(), 1..6).bind()) {
        val mentor = if (staff.isNotEmpty() && Arb.boolean().bind()) staff[Arb.int(staff.indices).bind()] else null
        val skills = Arb.set(strings, 0..3).bind()
        val ratings = Arb.map(strings, Arb.int(), 0, 3).bind()
        staff += Staff(id, strings.bind(), ds[Arb.int(ds.indices).bind()], mentor, skills, ratings)
    }
    staff
}

@Suppress("UNCHECKED_CAST")
private fun <T : Any> codec(cls: KClass<T>): TermCodec<T> = BuiltinCodecs.all.getValue(cls) as TermCodec<T>

/** Encodes, renders, parses and decodes: the path a value takes into a program text and back. */
private fun <T : Any> KClass<T>.roundTrip(value: T): Option<T> {
    val c = codec(this)
    return c.decode(kasp { parseTerm(c.encode(value).toString()) })
}

internal class MappingPropertySpec : FunSpec({

    test("every built-in codec round-trips its values through ASP text") {
        checkAll(300, strings) { String::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.int()) { Int::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.long()) { Long::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.short()) { Short::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.byte()) { Byte::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.boolean()) { Boolean::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.char()) { Char::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.bigInt(1..100)) { BigInteger::class.roundTrip(it) shouldBeSome it }
        // Compared by bits: NaN is not equal to itself, and -0.0 must stay negative.
        checkAll(300, Arb.double()) { Double::class.roundTrip(it).shouldBeSome().toBits() shouldBe it.toBits() }
        checkAll(300, Arb.float()) { Float::class.roundTrip(it).shouldBeSome().toBits() shouldBe it.toBits() }
        checkAll(300, Arb.bigDecimal()) { BigDecimal::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.localDate()) { LocalDate::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.localDateTime()) { LocalDateTime::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.localTime()) { LocalTime::class.roundTrip(it) shouldBeSome it }
        checkAll(300, Arb.uuid()) { UUID::class.roundTrip(it) shouldBeSome it }
    }

    test("integers are also read from strings, and no codec but Term's reads a function term") {
        checkAll(300, Arb.long()) { codec(Long::class).decode(Term.Str(it.toString())) shouldBeSome it }
        checkAll(300, Arb.int()) { codec(Int::class).decode(Term.Str(it.toString())) shouldBeSome it }
        val fn = Term.Fn("f", listOf(Term.Num(1)))
        for ((cls, c) in BuiltinCodecs.all - Term::class) withClue(cls) { c.decode(fn).shouldBeNone() }
    }

    test("map inputs become one fact per entry and read back as the same entries") {
        checkAll(200, Arb.map(strings, Arb.int(), 0, 6)) { input ->
            kasp { aspModule { input("m", input) }.solve().single().objects<KeyValue>("m") } shouldBe input.map { KeyValue(it.key, it.value) }.toSet()
        }
    }

    test("array inputs become one fact per element") {
        // Dept is an entity: distinct objects need distinct keys.
        checkAll(200, Arb.list(depts, 0..6).map { l -> l.distinctBy { it.code } }) { input ->
            kasp { aspModule { input("d", input.toTypedArray()) }.solve().single().objects<Dept>("d") } shouldBe input.toSet()
        }
    }

    test("entity graphs are rebuilt from the facts alone, references and associations included") {
        checkAll(200, staffLists) { staff ->
            // Facts written by one module, then solved again as plain text: no identity map is available,
            // so every reference has to be resolved from the facts of the referenced entity.
            val facts = kasp { aspModule { input("staff", staff) }.solve().single() }.atoms.joinToString("\n") { "$it." }
            withClue(facts) {
                kasp { Kasp.solve(facts).single().objects<Staff>("staff") } shouldBe staff.toSet()
            }
        }
    }

    test("generated identifiers are fresh: distinct, and different from the ids of the inputs") {
        // Entities created by rules get generated ids; the inputs' ids must not be reused.
        suspend fun <T : Any> check(
            inputs: Arb<List<T>>,
            relation: Relation<T>,
            id: (T) -> Any,
            label: (T) -> String,
            maxId: Long,
            addInputs: AspModule.(List<T>) -> Unit,
        ) = checkAll(150, inputs, Arb.int(1..5)) { given, n ->
            val result = either {
                aspModule {
                    addInputs(given)
                    output(relation)
                    rules((1..n).joinToString(" ") { "${relation.predicate}(label: \"gen#$it\")." })
                }.solve().single().list(relation)
            }
            val largest = given.mapNotNull { (id(it) as? Number)?.toLong() }.maxOrNull() ?: 0L
            withClue("input ids ${given.map(id)}, $n to generate") {
                if (largest + n > maxId) {
                    // Generating would wrap around to identifiers the inputs may use.
                    result.shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>().detail shouldContain "identifier"
                } else {
                    val generated = result.shouldBeRight().filter { label(it).startsWith("gen#") }.map(id)
                    generated.toSet() shouldHaveSize n
                    generated shouldNotContainAnyOf given.map(id)
                }
            }
        }
        val labels = strings.filterNot { it.startsWith("gen#") }
        // Ids near the ends of their type's range are the interesting ones for generation.
        val ints = Arb.choice(Arb.int(), Arb.of(Int.MAX_VALUE, Int.MAX_VALUE - 1, Int.MIN_VALUE, 0, 1))
        val shorts = Arb.choice(Arb.short(), Arb.of(Short.MAX_VALUE, (Short.MAX_VALUE - 1).toShort(), Short.MIN_VALUE, 0, 1))
        val bytes = Arb.choice(Arb.byte(), Arb.of(Byte.MAX_VALUE, (Byte.MAX_VALUE - 1).toByte(), Byte.MIN_VALUE, 0, 1))
        check(Arb.list(Arb.bind(ints, labels, ::IntEntity), 0..4).map { l -> l.distinctBy { it.id } }, relation("ent_int"), IntEntity::id, IntEntity::label, Int.MAX_VALUE.toLong()) {
            input("ent_int", it)
        }
        check(Arb.list(Arb.bind(shorts, labels, ::ShortEntity), 0..4).map { l -> l.distinctBy { it.id } }, relation("ent_short"), ShortEntity::id, ShortEntity::label, Short.MAX_VALUE.toLong()) {
            input("ent_short", it)
        }
        check(Arb.list(Arb.bind(bytes, labels, ::ByteEntity), 0..4).map { l -> l.distinctBy { it.id } }, relation("ent_byte"), ByteEntity::id, ByteEntity::label, Byte.MAX_VALUE.toLong()) {
            input("ent_byte", it)
        }
        check(Arb.list(Arb.bind(labels, labels, ::StringEntity), 0..4).map { l -> l.distinctBy { it.id } }, relation("ent_str"), StringEntity::id, StringEntity::label, Long.MAX_VALUE) {
            input("ent_str", it)
        }
    }

    test("cyclic references in facts are reported instead of looping") {
        checkAll(100, Arb.int(), Arb.int()) { a, b ->
            either { Kasp.solve("cyc_a($a,$b). cyc_b($b,$a).").single().objects<CycA>("cyc_a") }.shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>().detail shouldContain "cyclic"
        }
    }
})
