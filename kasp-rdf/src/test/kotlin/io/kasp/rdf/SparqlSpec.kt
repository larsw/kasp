package io.kasp.rdf

import arrow.core.raise.either
import io.kasp.Kasp
import io.kasp.KaspError
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.mapping.NULL_TERM
import io.kasp.relation
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import java.net.URI
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.NodeFactory

private const val EX = "http://example.org/"
private const val FOAF = "http://xmlns.com/foaf/0.1/"
private const val PREFIXES = "PREFIX ex: <$EX> PREFIX foaf: <$FOAF> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n"

private val PEOPLE = """
    @prefix ex: <$EX> .
    @prefix foaf: <$FOAF> .
    @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

    ex:alice foaf:name "Alice" ; foaf:age 42 ; foaf:knows ex:bob .
    ex:bob foaf:name "Bob"@en ; foaf:age 17 ; foaf:knows ex:carol .
    ex:carol foaf:name "carol" ; foaf:age "30"^^xsd:int ; foaf:knows ex:dave .
    ex:dave foaf:name "Dave" .

    ex:values ex:v 42, "5.0"^^xsd:decimal, "2.5"^^xsd:decimal, true, "Alice", "carol", "chat"@fr,
        "2024-02-29"^^xsd:date, "1.5E0"^^xsd:double, "1180591620717411303424"^^xsd:integer,
        "007", ex:y, [ ex:p 1 ] .

    ex:friends { ex:alice foaf:knows ex:carol . }
""".trimIndent()

private fun iri(local: String): Term = Term.iri(EX + local)

internal data class Member(val person: URI, val team: String)
internal data class TeamName(val team: String, val name: String)

internal class SparqlSpec : FunSpec({

    val fuseki = Fuseki(PEOPLE)
    afterSpec { fuseki.close() }

    test("SELECT solutions become facts, with IRIs as iri terms") {
        val module = aspModule {
            fromSparql(fuseki.store, "$PREFIXES SELECT ?person ?age WHERE { ?person foaf:age ?age }", "age")
            +"adult(P) :- age(P, A), A >= 18."
        }
        val adults = kasp { module.solve().single() }.atoms("adult").map { it.args.single() }
        adults shouldContainExactlyInAnyOrder listOf(iri("alice"), iri("carol"))
    }

    test("variables are the columns for named notation; unbound OPTIONAL values become null") {
        val module = aspModule {
            fromSparql(
                fuseki.store,
                "$PREFIXES SELECT ?person ?name ?age WHERE { ?person foaf:name ?name OPTIONAL { ?person foaf:age ?age } }",
                "person",
            )
            +"""
                named(N) :- person(name: N).
                ageUnknown(N) :- person(name: N, age: null).
            """
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("named").map { it.args.single() } shouldContainExactlyInAnyOrder
            listOf(Term.Str("Alice"), Term.Str("Bob"), Term.Sym("carol"), Term.Str("Dave"))
        answer.atoms("ageUnknown").map { it.args.single() } shouldBe listOf(Term.Str("Dave"))
    }

    test("literals follow the JDBC conventions") {
        val module = aspModule { fromSparql(fuseki.store, "$PREFIXES SELECT ?v WHERE { ex:values ex:v ?v }", "v") }
        val values = kasp { module.solve().single() }.atoms("v").map { it.args.single() }
        values.filterNot { it is Term.Fn && it.name == BNODE } shouldContainExactlyInAnyOrder listOf(
            Term.Num(42), Term.Num(5), Term.Str("2.5"), Term.TRUE, Term.Str("Alice"), Term.Sym("carol"),
            Term.Sym("chat"), Term.Str("2024-02-29"), Term.Str("1.5E0"), Term.Str("1180591620717411303424"),
            Term.Str("007"), iri("y"),
        )
        values.count { it is Term.Fn && it.name == BNODE } shouldBe 1
    }

    test("parameters are substituted for query variables") {
        val module = aspModule {
            fromSparql(
                fuseki.store,
                "$PREFIXES SELECT ?person WHERE { ?person foaf:age ?age FILTER(?age >= ?min) }",
                "adult",
                mapOf("min" to 18),
            )
            fromSparql(fuseki.store, "$PREFIXES SELECT ?friend WHERE { ?who foaf:knows ?friend }", "friend", mapOf("who" to URI(EX + "alice")))
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("adult").map { it.args.single() } shouldContainExactlyInAnyOrder listOf(iri("alice"), iri("carol"))
        answer.atoms("friend").map { it.args.single() } shouldBe listOf(iri("bob"))
    }

    test("fromGraph reads the triples of the default graph or of a named graph") {
        val module = aspModule {
            fromGraph(fuseki.store)
            fromGraph(fuseki.store, "friendship", graph = EX + "friends")
            +"""
                knows(X, Y) :- triple(X, iri("${FOAF}knows"), Y).
                reaches(X, Y) :- knows(X, Y).
                reaches(X, Z) :- reaches(X, Y), knows(Y, Z).
                viaFriendship(X, Y) :- friendship(s: X, o: Y).
            """
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("reaches").size shouldBe 6
        ("""reaches(iri("${EX}alice"),iri("${EX}dave"))""" in answer) shouldBe true
        answer.atoms("viaFriendship").map { it.args } shouldBe listOf(listOf(iri("alice"), iri("carol")))
    }

    test("toGraph writes derived triples in one update, with or without a property") {
        val module = aspModule {
            fromGraph(fuseki.store)
            +"""
                knows(X, Y) :- triple(X, iri("${FOAF}knows"), Y).
                reaches(X, Y) :- knows(X, Y).
                reaches(X, Z) :- reaches(X, Y), knows(Y, Z).
                adult(P) :- triple(P, iri("${FOAF}age"), A), A >= 18.
                age(S, P, O) :- triple(S, P, O), P = iri("${FOAF}age").
            """
        }
        val answer = kasp { module.solve().single() }
        kasp { answer.toGraph(fuseki.store, "reaches", property = EX + "reaches", graph = EX + "derived") } shouldBe 6
        kasp { answer.toGraph(fuseki.store, "adult", property = EX + "isAdult", graph = EX + "derived") } shouldBe 2
        kasp { answer.toGraph(fuseki.store, "age", graph = EX + "ages") } shouldBe 3

        fuseki.select("$PREFIXES SELECT ?s ?o WHERE { GRAPH ex:derived { ?s ex:reaches ?o } }").size shouldBe 6
        fuseki.ask("$PREFIXES ASK { GRAPH ex:derived { ex:alice ex:isAdult true . ex:carol ex:isAdult true } }") shouldBe true
        fuseki.ask("$PREFIXES ASK { GRAPH ex:ages { ex:alice foaf:age 42 . ex:carol foaf:age 30 . ex:bob foaf:age 17 } }") shouldBe true
    }

    test("a failed write leaves the store unchanged") {
        val answer = kasp {
            aspModule { +"""bad(iri("${EX}a"), 1). bad("not an IRI", 2).""" }.solve().single()
        }
        either { answer.toGraph(fuseki.store, "bad", property = EX + "p", graph = EX + "bad") }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>().message shouldContain "subject"
        fuseki.ask("$PREFIXES ASK { GRAPH ex:bad { ?s ?p ?o } }") shouldBe false

        val good = kasp { aspModule { +"""good(iri("${EX}a"), 1).""" }.solve().single() }
        either { good.toGraph(RdfStore(fuseki.readOnlyUrl), "good", property = EX + "p", graph = EX + "good") }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        fuseki.ask("$PREFIXES ASK { GRAPH ex:good { ?s ?p ?o } }") shouldBe false
    }

    test("errors are typed values") {
        fun solveWith(store: RdfStore, query: String, parameters: Map<String, Any> = emptyMap()) =
            either { aspModule { fromSparql(store, query, "p", parameters) }.solve().toList() }

        solveWith(fuseki.store, "SELECT ?x WHERE { ?x").shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        solveWith(fuseki.store, "ASK { ?s ?p ?o }").shouldBeLeft().message shouldContain "SELECT"
        solveWith(RdfStore("http://127.0.0.1:1/ds"), "SELECT ?s WHERE { ?s ?p ?o }")
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        solveWith(fuseki.store, "SELECT ?s WHERE { ?s ?p ?x }", mapOf("x" to Any()))
            .shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()

        val pairs = kasp { aspModule { +"pair(a, b)." }.solve().single() }
        either { pairs.toGraph(fuseki.store, "pair") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
        either { NULL_TERM.toNode() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
    }

    test("terms and nodes at the edges of the conversion") {
        NodeFactory.createVariable("x").toTerm() shouldBe Term.Str("?x")
        NodeFactory.createLiteralDT("yes", XSDDatatype.XSDboolean).toTerm() shouldBe Term.Str("yes")
        kasp { Term.Inf.toNode() } shouldBe NodeFactory.createLiteralString("#inf")
        kasp { Term.Fn("f", listOf(Term.Num(1))).toNode() } shouldBe NodeFactory.createLiteralString("f(1)")
        either { Term.Var("X").toNode() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
            .detail shouldBe "the term is not ground"
        val mixed = kasp { Kasp.solve("e(a, b, c). e(a, b).").single() }
        either { mixed.toGraph(fuseki.store, "e") }.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
            .message shouldContain "predicate 'e' is used with several arities"
    }

    test("parameters of every supported type are substituted as RDF terms") {
        val local = RdfStore(fuseki.dataset)
        val values: List<Pair<Any, Term>> = listOf(
            URI(EX + "alice") to iri("alice"),
            "New York" to Term.Str("New York"),
            "rome" to Term.Sym("rome"),
            true to Term.TRUE,
            7 to Term.Num(7), 7L to Term.Num(7), 7.toShort() to Term.Num(7), 7.toByte() to Term.Num(7),
            java.math.BigInteger("7") to Term.Num(7),
            java.math.BigDecimal("3.0") to Term.Num(3), java.math.BigDecimal("2.50") to Term.Str("2.50"),
            1.5 to Term.Str("1.5"), 1.5f to Term.Str("1.5"),
            java.time.LocalDate.of(2024, 2, 29) to Term.Str("2024-02-29"),
            java.time.LocalDateTime.of(2024, 2, 29, 12, 30) to Term.Str("2024-02-29T12:30"),
            java.time.Instant.parse("2024-02-29T12:30:00Z") to Term.Str("2024-02-29T12:30:00Z"),
            iri("bob") to iri("bob"),
            org.apache.jena.graph.NodeFactory.createURI(EX + "carol") to iri("carol"),
            org.apache.jena.rdf.model.ResourceFactory.createResource(EX + "dave") to iri("dave"),
        )
        for ((value, expected) in values) {
            val module = aspModule { fromSparql(local, "SELECT ?v WHERE { BIND(?x AS ?v) }", "v", mapOf("x" to value)) }
            kasp { module.solve().single() }.atoms("v").map { it.args.single() } shouldBe listOf(expected)
        }
    }

    test("a local Jena dataset works like a remote endpoint") {
        val local = RdfStore(fuseki.dataset)
        val module = aspModule {
            fromSparql(local, "$PREFIXES SELECT ?person ?age WHERE { ?person foaf:age ?age }", "age")
            +"minor(P) :- age(P, A), A < 18."
        }
        val answer = kasp { module.solve().single() }
        kasp { answer.toGraph(local, "minor", property = EX + "isMinor", graph = EX + "minors") } shouldBe 1
        val remote = aspModule { fromSparql(fuseki.store, "$PREFIXES SELECT ?p WHERE { GRAPH ex:minors { ?p ex:isMinor true } }", "minor") }
        kasp { remote.solve().single() }.atoms("minor").map { it.args.single() } shouldBe listOf(iri("bob"))
    }

    test("objects with java.net.URI properties join RDF data") {
        val module = aspModule {
            input("member", listOf(Member(URI(EX + "alice"), "red"), Member(URI(EX + "dave"), "blue")))
            fromSparql(fuseki.store, "$PREFIXES SELECT ?person ?name WHERE { ?person foaf:name ?name }", "name")
            +"teamName(T, N) :- member(P, T), name(P, N)."
        }
        val answer = kasp { module.solve().single() }
        kasp { answer[relation<TeamName>("teamName")] } shouldBe setOf(TeamName("red", "Alice"), TeamName("blue", "Dave"))
        kasp { answer[relation<Member>("member")] }.map { it.person } shouldContainExactlyInAnyOrder
            listOf(URI(EX + "alice"), URI(EX + "dave"))
    }
})
