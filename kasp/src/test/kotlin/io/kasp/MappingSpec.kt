package io.kasp

import arrow.core.Option
import arrow.core.raise.either
import arrow.core.toOption
import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspColumn
import io.kasp.mapping.AspId
import io.kasp.mapping.AspPredicate
import io.kasp.mapping.AspTransient
import io.kasp.mapping.Mapper
import io.kasp.mapping.TermCodec
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeNone
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.types.shouldBeSameInstanceAs
import io.kasp.syntax.parseTerm
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.enum
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.orNull
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll
import java.net.URI
import java.time.LocalDate

internal enum class Colour { RED, GREEN, DARK_BLUE }

internal data class Address(val city: String, val zip: Int)
internal data class Person(val name: String, val age: Int, val address: Address, val favourite: Colour? = null)
internal data class Tree(val label: String, val child: Tree?)
internal data class Bag(val items: List<String>)
internal data class Event(val name: String, val day: LocalDate)
internal data class Link(val name: String, val target: URI)

@AspPredicate("emp")
internal data class Emp(@AspId val id: Int, @AspColumn("fullName") val name: String, @AspTransient val cache: String = "")

internal data class Team(@AspId val id: String, val lead: Emp, @AspAssociation("member") val members: Set<Emp>)

internal class Money(val cents: Long)

// Every association kind, keys made of references, generated identifiers, and mapping errors.
internal data class Route(
    @AspId val id: Int,
    @AspAssociation("stop") val stops: List<String>,
    @AspAssociation("via") val via: Collection<Address>,
)
internal data class Badge(@AspId val owner: Emp, @AspAssociation("access") val rooms: Set<Int>)
internal data class Ticket(@AspId val id: Long, val title: String)
internal data class Tiny(@AspId val id: Byte, val name: String)
internal data class Tagged(@AspAssociation("tag") val tags: Set<String>)
internal data class Grid(@AspId val id: Int, @AspAssociation("cell") val rows: Set<List<String>>)
internal class Shelf(@AspId val id: Int, @AspAssociation("slot") val slots: Array<String>)
internal data class Cached(@AspId val id: Int, @AspTransient val cache: String)
internal data class Positive(val n: Int) {
    init {
        require(n > 0) { "n must be positive, was $n" }
    }
}

internal class MappingSpec : FunSpec({

    fun facts(block: AspModule.() -> Unit): Set<String> =
        kasp { aspModule(block = block).solve().single() }.atoms.map { it.toString() }.toSet()

    test("strings that are not canonical integers stay strings, so they round-trip") {
        for (text in listOf("-0", "00", "-01", "+1")) {
            val module = aspModule { input("v", listOf(text)); +"copy(X) :- v(X)." }
            kasp { module.solve().single().objects<String>("copy") } shouldBe setOf(text)
        }
    }

    test("basic values become terms following JASP's toString rule") {
        facts {
            input("v", listOf("rome", "New York", "42", "007"))
            input("n", listOf(1, -2))
            input("b", listOf(true))
        } shouldBe setOf("v(rome)", "v(\"New York\")", "v(42)", "v(\"007\")", "n(1)", "n(-2)", "b(true)")
    }

    test("objects become one fact per object, nested values are embedded") {
        val people = listOf(Person("ann", 31, Address("Oslo", 150), Colour.DARK_BLUE), Person("bob", 40, Address("Rome", 100)))
        facts { input("person", people) } shouldBe setOf(
            "person(ann,31,\"Oslo\",150,dark_blue)",
            "person(bob,40,\"Rome\",100,null)",
        )
    }

    test("facts round-trip to objects") {
        val people = setOf(Person("ann", 31, Address("Oslo", 150), Colour.RED), Person("bob", 40, Address("Rome", 100)))
        val module = aspModule {
            input("person", people)
            rules("copy(N,A,C,Z,F) :- person(N,A,C,Z,F).")
        }
        kasp { module.solve().single().objects<Person>("copy") } shouldBe people
    }

    test("dates and custom codecs") {
        val mapper = Mapper {
            codec(Money::class, object : TermCodec<Money> {
                override fun encode(value: Money): Term = Term.Num(value.cents)
                override fun decode(term: Term): Option<Money> = (term as? Term.Num).toOption().map { Money(it.value) }
            })
        }
        val module = aspModule(mapper = mapper) {
            input("event", listOf(Event("launch", LocalDate.of(2026, 12, 10))))
            input("price", listOf(Money(250)))
            rules("""late(N) :- event(N, D), D > "2026-06-01". total(S) :- S = #sum{C : price(C)}.""")
        }
        val answer = kasp { module.solve().single() }
        ("late(launch)" in answer) shouldBe true
        kasp { answer.list(relation<Money>("price")) }.single().cents shouldBe 250
    }

    test("java.net.URI values become iri terms and back; plain strings are read as URIs too") {
        val alice = Link("alice", URI("http://example.org/alice"))
        facts { input("link", listOf(alice)) } shouldBe setOf("link(alice,iri(\"http://example.org/alice\"))")
        val module = aspModule {
            input("link", listOf(alice))
            rules(
                """
                copy(N, U) :- link(N, U).
                copy(bob, "http://example.org/bob").
                """,
            )
        }
        kasp { module.solve().single().objects<Link>("copy") } shouldBe setOf(alice, Link("bob", URI("http://example.org/bob")))
        Term.iriOf(Term.iri("http://example.org/a")) shouldBeSome "http://example.org/a"
        Term.iriOf(Term.Str("http://example.org/a")).shouldBeNone()
    }

    test("conversion errors are reported") {
        either { Kasp.solve("p(a).").single().objects<Int>("p") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
    }

    test("reading with the wrong arity is reported") {
        either { Kasp.solve("p(1,2).").single().objects<Int>("p") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
    }

    test("recursive types are rejected (JASP-core)") {
        either { aspModule { input("tree", listOf(Tree("a", null))) }.solve() }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.MappingError>().detail shouldContain "recursive"
    }

    test("collection fields need an association") {
        either { aspModule { input("bag", listOf(Bag(listOf("x")))) }.solve() }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.MappingError>().detail shouldContain "@AspAssociation"
    }

    test("entities: annotations, references by key and associations") {
        val a = Emp(1, "Ann")
        val b = Emp(2, "Bob")
        val team = Team("core", a, setOf(a, b))
        val module = aspModule {
            input("team", listOf(team))
            rules("""
                lead(N) :- team(T, L), emp(id: L, fullName: N).
                size(T, K) :- team(T, _), K = #count{E : member(T, E)}.
                copy(T, L) :- team(T, L).
            """)
        }
        val answer = kasp { module.solve().single() }
        answer.atoms.map { it.toString() } shouldContainExactlyInAnyOrder listOf(
            "team(core,1)", "emp(1,\"Ann\")", "emp(2,\"Bob\")", "member(core,1)", "member(core,2)",
            "lead(\"Ann\")", "size(core,2)", "copy(core,1)",
        )
        // References resolve to the very objects given as input; associations are rebuilt.
        val copy = kasp { answer.objects<Team>("copy") }.single()
        copy.lead shouldBeSameInstanceAs a
        copy.members shouldBe setOf(a, b)
    }

    test("named notation and arity validation use the mapped schemas") {
        val people = listOf(Person("ann", 31, Address("Oslo", 150)), Person("cid", 17, Address("Oslo", 150)))
        val module = aspModule {
            input("person", people)
            rules("adult(N) :- person(name: N, age: A), A >= 18. inOslo(N) :- person(name: N, address.city: \"Oslo\").")
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("adult").map { it.toString() } shouldBe listOf("adult(ann)")
        answer.atoms("inOslo").size shouldBe 2

        either { aspModule { input("person", people); rules("x(N) :- person(name: N, height: H).") }.solve() }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownColumn>().column shouldBe "height"
        either { aspModule { input("person", people); rules("x(N) :- person(N, A).") }.solve() }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>().expected shouldBe 5
    }

    test("generated identifiers for entities created by rules") {
        val module = aspModule {
            output<Emp>("emp")
            rules("emp(fullName: \"Zed\"). emp(fullName: \"Yan\").")
        }
        val emps = kasp { module.solve().single().objects<Emp>("emp") }
        emps.map { it.name }.toSet() shouldBe setOf("Zed", "Yan")
        emps.map { it.id }.toSet() shouldBe setOf(1, 2)
    }

    test("associations of every collection kind, embedded elements and keys made of references round-trip") {
        val cy = Emp(3, "Cy")
        val module = aspModule {
            input("route", listOf(Route(1, listOf("a", "b"), listOf(Address("Oslo", 150)))))
            input("badge", listOf(Badge(cy, setOf(101, 102))))
            rules("route2(R) :- route(R). badge2(E) :- badge(E).")
        }
        val answer = kasp { module.solve().single() }
        val route = kasp { answer.objects<Route>("route2") }.single()
        route.stops.toSet() shouldBe setOf("a", "b")
        route.via shouldBe listOf(Address("Oslo", 150))
        val badge = kasp { answer.objects<Badge>("badge2") }.single()
        badge.owner shouldBeSameInstanceAs cy
        badge.rooms shouldBe setOf(101, 102)
    }

    test("identifiers are generated for every integer type, until the type has none left") {
        val ticket = kasp { aspModule { output<Ticket>("ticket"); rules("ticket(title: x).") }.solve().single().objects<Ticket>("ticket") }
        ticket.single().id shouldBe 1L
        val module = aspModule {
            input("tiny", listOf(Tiny(Byte.MAX_VALUE, "max")))
            rules("tiny(name: new).")
        }
        either { module.solve().single().objects<Tiny>("tiny") }.shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>()
            .detail shouldBe "no Byte identifier is left above 127 to generate"
    }

    test("mapping errors name the type and say what is wrong") {
        fun writing(block: AspModule.() -> Unit): String =
            either { aspModule(block = block).solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>().detail
        writing { input("tagged", listOf(Tagged(setOf("a")))) } shouldBe
            "property 'tags': only entities (classes with an @AspId) can own associations"
        writing { input("grid", listOf(Grid(1, setOf(listOf("a"))))) } shouldBe "nested collections are not supported"
        writing { input("shelf", listOf(Shelf(1, arrayOf("a")))) } shouldBe "association 'slots' is not a collection"

        either { Kasp.solve("cached(1).").single().objects<Cached>("cached") }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.MappingError>().detail shouldBe "transient property 'cache' needs a default value"
        either { Kasp.solve("positive(-1).").single().objects<Positive>("positive") }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.MappingError>().detail shouldBe "constructor failed: n must be positive, was -1"
        either { Kasp.solve("team(core, 7).").single().objects<Team>("team") }.shouldBeLeft()
            .shouldBeInstanceOf<KaspError.ConversionError>().detail shouldBe "no Emp with this key among the inputs or in predicate 'emp'"
    }

    test("any set of objects round-trips through facts, a copying rule and back") {
        val strings = Arb.string(0..8, Arb.choice(Codepoint.printableAscii(), Arb.of(listOf('"', '\\', '\n', 'é').map { Codepoint(it.code) })))
        val addresses = Arb.bind(strings, Arb.int(), ::Address)
        val people = Arb.bind(strings, Arb.int(), addresses, Arb.enum<Colour>().orNull()) { n, a, ad, c -> Person(n, a, ad, c) }
        checkAll(300, Arb.set(people, 0..5)) { input ->
            val module = aspModule {
                input("person", input)
                rules("copy(N,A,C,Z,F) :- person(N,A,C,Z,F).")
            }
            kasp { module.solve().single().objects<Person>("copy") } shouldBe input
        }
    }

    test("term() renders any string so that it parses back to the same term") {
        checkAll(1000, Arb.string(0..12, Codepoint.printableAscii())) { s ->
            val t = term(s)
            kasp { parseTerm(t.toString()) } shouldBe t
        }
    }
})
