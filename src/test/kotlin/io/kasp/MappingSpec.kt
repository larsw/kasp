package io.kasp

import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspColumn
import io.kasp.mapping.AspId
import io.kasp.mapping.AspPredicate
import io.kasp.mapping.AspTransient
import io.kasp.mapping.Mapper
import io.kasp.mapping.TermCodec
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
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
import java.time.LocalDate

internal enum class Colour { RED, GREEN, DARK_BLUE }

internal data class Address(val city: String, val zip: Int)
internal data class Person(val name: String, val age: Int, val address: Address, val favourite: Colour? = null)
internal data class Tree(val label: String, val child: Tree?)
internal data class Bag(val items: List<String>)
internal data class Event(val name: String, val day: LocalDate)

@AspPredicate("emp")
internal data class Emp(@AspId val id: Int, @AspColumn("fullName") val name: String, @AspTransient val cache: String = "")

internal data class Team(@AspId val id: String, val lead: Emp, @AspAssociation("member") val members: Set<Emp>)

internal class Money(val cents: Long)

internal class MappingSpec : FunSpec({

    fun facts(block: AspModule.() -> Unit): Set<String> =
        aspModule(block = block).solve().shouldBeRight().single().atoms.map { it.toString() }.toSet()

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
        val answer = aspModule {
            input("person", people)
            rules("copy(N,A,C,Z,F) :- person(N,A,C,Z,F).")
        }.solve().shouldBeRight().single()
        answer.objects<Person>("copy").shouldBeRight() shouldBe people
    }

    test("dates and custom codecs") {
        val mapper = Mapper {
            codec(Money::class, object : TermCodec<Money> {
                override fun encode(value: Money): Term = Term.Num(value.cents)
                override fun decode(term: Term): Money? = (term as? Term.Num)?.let { Money(it.value) }
            })
        }
        val module = aspModule(mapper = mapper) {
            input("event", listOf(Event("launch", LocalDate.of(2026, 12, 10))))
            input("price", listOf(Money(250)))
            rules("""late(N) :- event(N, D), D > "2026-06-01". total(S) :- S = #sum{C : price(C)}.""")
        }
        val answer = module.solve().shouldBeRight().single()
        ("late(launch)" in answer) shouldBe true
        answer.list(relation<Money>("price")).shouldBeRight().single().cents shouldBe 250
    }

    test("conversion errors are reported") {
        val answer = Kasp.solve("p(a).").shouldBeRight().single()
        answer.objects<Int>("p").shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
    }

    test("reading with the wrong arity is reported") {
        val answer = Kasp.solve("p(1,2).").shouldBeRight().single()
        answer.objects<Int>("p").shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
    }

    test("recursive types are rejected (JASP-core)") {
        aspModule { input("tree", listOf(Tree("a", null))) }.solve().shouldBeLeft()
            .shouldBeInstanceOf<KaspError.MappingError>().detail shouldContain "recursive"
    }

    test("collection fields need an association") {
        aspModule { input("bag", listOf(Bag(listOf("x")))) }.solve().shouldBeLeft()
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
        val answer = module.solve().shouldBeRight().single()
        answer.atoms.map { it.toString() } shouldContainExactlyInAnyOrder listOf(
            "team(core,1)", "emp(1,\"Ann\")", "emp(2,\"Bob\")", "member(core,1)", "member(core,2)",
            "lead(\"Ann\")", "size(core,2)", "copy(core,1)",
        )
        // References resolve to the very objects given as input; associations are rebuilt.
        val copy = answer.objects<Team>("copy").shouldBeRight().single()
        copy.lead shouldBeSameInstanceAs a
        copy.members shouldBe setOf(a, b)
    }

    test("named notation and arity validation use the mapped schemas") {
        val people = listOf(Person("ann", 31, Address("Oslo", 150)), Person("cid", 17, Address("Oslo", 150)))
        val module = aspModule {
            input("person", people)
            rules("adult(N) :- person(name: N, age: A), A >= 18. inOslo(N) :- person(name: N, address.city: \"Oslo\").")
        }
        val answer = module.solve().shouldBeRight().single()
        answer.atoms("adult").map { it.toString() } shouldBe listOf("adult(ann)")
        answer.atoms("inOslo").size shouldBe 2

        aspModule { input("person", people); rules("x(N) :- person(name: N, height: H).") }
            .solve().shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownColumn>().column shouldBe "height"
        aspModule { input("person", people); rules("x(N) :- person(N, A).") }
            .solve().shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>().expected shouldBe 5
    }

    test("generated identifiers for entities created by rules") {
        val module = aspModule {
            output<Emp>("emp")
            rules("emp(fullName: \"Zed\"). emp(fullName: \"Yan\").")
        }
        val emps = module.solve().shouldBeRight().single().objects<Emp>("emp").shouldBeRight()
        emps.map { it.name }.toSet() shouldBe setOf("Zed", "Yan")
        emps.map { it.id }.toSet() shouldBe setOf(1, 2)
    }

    test("any set of objects round-trips through facts, a copying rule and back") {
        val strings = Arb.string(0..8, Arb.choice(Codepoint.printableAscii(), Arb.of(listOf('"', '\\', '\n', 'é').map { Codepoint(it.code) })))
        val addresses = Arb.bind(strings, Arb.int(), ::Address)
        val people = Arb.bind(strings, Arb.int(), addresses, Arb.enum<Colour>().orNull()) { n, a, ad, c -> Person(n, a, ad, c) }
        checkAll(300, Arb.set(people, 0..5)) { input ->
            val answer = aspModule {
                input("person", input)
                rules("copy(N,A,C,Z,F) :- person(N,A,C,Z,F).")
            }.solve().shouldBeRight().single()
            answer.objects<Person>("copy").shouldBeRight() shouldBe input
        }
    }

    test("term() renders any string so that it parses back to the same term") {
        checkAll(1000, Arb.string(0..12, Codepoint.printableAscii())) { s ->
            val t = term(s)
            parseTerm(t.toString()).shouldBeRight() shouldBe t
        }
    }
})
