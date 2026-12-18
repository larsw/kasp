package io.kasp.rdf

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.module.Selection
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.pair
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll
import org.apache.jena.datatypes.TypeMapper
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.Dataset
import org.apache.jena.query.DatasetFactory
import org.apache.jena.query.QueryFactory
import org.apache.jena.system.Txn

private const val EX = "http://example.org/"
private const val XSD = "http://www.w3.org/2001/XMLSchema#"
private const val CELSIUS = "http://example.org/dt/celsius"

private fun lit(lexical: String, datatype: XSDDatatype): Node = NodeFactory.createLiteralDT(lexical, datatype)
private fun lit(lexical: String, datatype: String): Node =
    NodeFactory.createLiteralDT(lexical, TypeMapper.getInstance().getSafeTypeByName(datatype))

private fun typed(lexical: String, datatype: String): Term = Term.Fn(TYPED_LITERAL, listOf(Term.Str(lexical), Term.iri(datatype)))
private fun lang(text: String, vararg tagAndDirection: String): Term =
    Term.Fn(LANG_STRING, (listOf(text) + tagAndDirection).map(Term::Str))

private fun exact(node: Node): Term = node.toTerm(LiteralMapping.Exact)

/** A literal, the term LiteralMapping.Exact reads it as, and a name for the test. */
private data class Case(val name: String, val node: Node, val term: Term) {
    override fun toString(): String = name
}

private val cases = listOf(
    Case("xsd:string symbol", NodeFactory.createLiteralString("chat"), Term.Sym("chat")),
    Case("xsd:string with spaces", NodeFactory.createLiteralString("le chat"), Term.Str("le chat")),
    Case("xsd:string that reads as an integer", NodeFactory.createLiteralString("42"), Term.Str("42")),
    Case("xsd:string true", NodeFactory.createLiteralString("true"), Term.Str("true")),
    Case("xsd:string null", NodeFactory.createLiteralString("null"), Term.Str("null")),
    Case("xsd:string empty", NodeFactory.createLiteralString(""), Term.Str("")),
    Case("xsd:integer", lit("42", XSDDatatype.XSDinteger), Term.Num(42)),
    Case("xsd:integer negative", lit("-7", XSDDatatype.XSDinteger), Term.Num(-7)),
    Case("xsd:integer leading zero", lit("007", XSDDatatype.XSDinteger), typed("007", XSD + "integer")),
    Case("xsd:integer plus sign", lit("+7", XSDDatatype.XSDinteger), typed("+7", XSD + "integer")),
    Case("xsd:integer beyond Long", lit("1180591620717411303424", XSDDatatype.XSDinteger), typed("1180591620717411303424", XSD + "integer")),
    Case("xsd:int", lit("5", XSDDatatype.XSDint), typed("5", XSD + "int")),
    Case("xsd:decimal", lit("2.5", XSDDatatype.XSDdecimal), typed("2.5", XSD + "decimal")),
    Case("xsd:decimal whole", lit("5.0", XSDDatatype.XSDdecimal), typed("5.0", XSD + "decimal")),
    Case("xsd:double", lit("1.5E0", XSDDatatype.XSDdouble), typed("1.5E0", XSD + "double")),
    Case("xsd:double NaN", lit("NaN", XSDDatatype.XSDdouble), typed("NaN", XSD + "double")),
    Case("xsd:boolean true", lit("true", XSDDatatype.XSDboolean), Term.TRUE),
    Case("xsd:boolean false", lit("false", XSDDatatype.XSDboolean), Term.FALSE),
    Case("xsd:boolean 1", lit("1", XSDDatatype.XSDboolean), typed("1", XSD + "boolean")),
    Case("xsd:dateTime", lit("2024-02-29T12:30:00Z", XSDDatatype.XSDdateTime), typed("2024-02-29T12:30:00Z", XSD + "dateTime")),
    Case("xsd:dateTime with offset", lit("2024-02-29T12:30:00+01:00", XSDDatatype.XSDdateTime), typed("2024-02-29T12:30:00+01:00", XSD + "dateTime")),
    Case("xsd:date", lit("2024-02-29", XSDDatatype.XSDdate), typed("2024-02-29", XSD + "date")),
    Case("ill-formed xsd:integer", lit("many", XSDDatatype.XSDinteger), typed("many", XSD + "integer")),
    Case("language tag fr", NodeFactory.createLiteralLang("chat", "fr"), lang("chat", "fr")),
    Case("language tag en", NodeFactory.createLiteralLang("chat", "en"), lang("chat", "en")),
    Case("language tag with region", NodeFactory.createLiteralLang("colour", "en-GB"), lang("colour", "en-GB")),
    Case("language tag and direction", NodeFactory.createLiteralDirLang("قط", "ar", "rtl"), lang("قط", "ar", "rtl")),
    Case("custom datatype", lit("21.5", CELSIUS), typed("21.5", CELSIUS)),
    Case("custom datatype, string-like lexical form", lit("x y \"z\"", CELSIUS), typed("x y \"z\"", CELSIUS)),
)

private val nodes = cases.map { it.node }

private fun dataset(triples: Collection<Triple>): Dataset = DatasetFactory.createTxnMem().also { ds ->
    Txn.executeWrite(ds) { triples.forEach(ds.asDatasetGraph().defaultGraph::add) }
}

private fun namedGraph(dataset: Dataset, graph: String): Set<Triple> =
    Txn.calculateRead(dataset) { dataset.asDatasetGraph().getGraph(NodeFactory.createURI(graph)).find().toSet() }

private fun subject(i: Int): Node = NodeFactory.createURI("${EX}s$i")
private val P: Node = NodeFactory.createURI("${EX}p")

/** Reads the default graph exactly, copies it with a rule, and writes the copy to [graph]. */
private fun copyExactly(store: RdfStore, graph: String): Int {
    val answer = kasp {
        aspModule {
            fromGraph(store, literals = LiteralMapping.Exact)
            +"copy(S, P, O) :- triple(S, P, O)."
        }.solve().single()
    }
    return kasp { answer.toGraph(store, "copy", graph = graph) }
}

// ---- generators for the randomized checks ---------------------------------------------------

private val datatypes: List<String> = listOf(
    XSD + "string", XSD + "integer", XSD + "int", XSD + "decimal", XSD + "double", XSD + "boolean",
    XSD + "dateTime", XSD + "date", XSD + "token", CELSIUS, "${EX}dt/other",
)

/** Lexical forms that are easy to map wrongly: symbols, integers in several forms, booleans, odd text. */
private val lexicals: Arb<String> = Arb.choice(
    Arb.of("chat", "Chat", "true", "false", "null", "not", "1", "0", "", " ", "007", "-0", "+5", "5.0", "NaN", "INF", "2024-02-29"),
    Arb.long().map { it.toString() },
    Arb.string(0..6),
)

private val tags: Arb<String> = Arb.of("fr", "en", "en-GB", "EN", "de-CH-1996", "nb")

/** Literals of every kind: typed, language-tagged, and language-tagged with a direction. */
private val literals: Arb<Node> = arbitrary {
    val lexical = lexicals.bind()
    when (Arb.int(0..5).bind()) {
        0 -> NodeFactory.createLiteralLang(lexical, tags.bind())
        1 -> NodeFactory.createLiteralDirLang(lexical, tags.bind(), Arb.of("ltr", "rtl").bind())
        else -> lit(lexical, Arb.of(datatypes).bind())
    }
}

private val objects: Arb<Node> = Arb.choice(literals, Arb.int(0..3).map { NodeFactory.createURI("${EX}o$it") })

private val graphs: Arb<Set<Triple>> =
    Arb.set(Arb.bind(Arb.int(0..4), Arb.of("p", "q"), objects) { s, p, o -> Triple.create(subject(s), NodeFactory.createURI(EX + p), o) }, 0..15)

private val constants: List<String> = listOf(
    "lang(\"chat\", \"fr\")", "lang(\"chat\", \"en\")", "lang(\"chat\", \"ar\", \"rtl\")",
    "typed(\"5\", iri(\"${XSD}int\"))", "typed(\"007\", iri(\"${XSD}integer\"))", "typed(\"21.5\", iri(\"$CELSIUS\"))",
    "typed(\"2024-02-29\", iri(\"${XSD}date\"))", "typed(5, iri(\"${XSD}integer\"))", "chat", "\"chat\"", "5", "true",
)

private val pushDownGraph: List<Triple> = listOf(
    NodeFactory.createLiteralLang("chat", "fr"), NodeFactory.createLiteralLang("chat", "en"), NodeFactory.createLiteralString("chat"),
    NodeFactory.createLiteralDirLang("chat", "ar", "rtl"), lit("5", XSDDatatype.XSDint), lit("5", XSDDatatype.XSDinteger),
    lit("007", XSDDatatype.XSDinteger), lit("21.5", CELSIUS), lit("2024-02-29", XSDDatatype.XSDdate), lit("true", XSDDatatype.XSDboolean),
).mapIndexed { i, o -> Triple.create(subject(i), P, o) }

private fun answers(module: AspModule, pushDown: Boolean): Set<String> {
    module.pushDown = pushDown
    return kasp { module.solve().map { it.toString() }.toSet() }
}

@OptIn(ExperimentalKotest::class)
internal class RdfLiteralSpec : FunSpec({

    context("LiteralMapping.Exact reads each literal as one term, and writes it back as the same literal") {
        cases.forEach { (name, node, term) ->
            test(name) {
                exact(node) shouldBe term
                either { term.toNode() }.shouldBeRight() shouldBe node
            }
        }
    }

    test("LiteralMapping.Plain, the default, still drops language tags and datatypes") {
        NodeFactory.createLiteralLang("chat", "fr").toTerm() shouldBe Term.Sym("chat")
        NodeFactory.createLiteralLang("chat", "en").toTerm(LiteralMapping.Plain) shouldBe Term.Sym("chat")
        lit("5.0", XSDDatatype.XSDdecimal).toTerm() shouldBe Term.Num(5)
        lit("2024-02-29", XSDDatatype.XSDdate).toTerm() shouldBe Term.Str("2024-02-29")
        NodeFactory.createLiteralString("42").toTerm() shouldBe Term.Num(42)
    }

    test("triple terms keep the datatypes and language tags of their objects") {
        val node = NodeFactory.createTripleTerm(subject(0), P, NodeFactory.createLiteralLang("chat", "fr"))
        val term = exact(node)
        term shouldBe Term.Fn(TRIPLE_TERM, listOf(Term.iri("${EX}s0"), Term.iri("${EX}p"), lang("chat", "fr")))
        either { term.toNode() }.shouldBeRight() shouldBe node
    }

    test("a graph read exactly and written back by a rule is the same graph (local dataset)") {
        val triples = nodes.mapIndexed { i, o -> Triple.create(subject(i), P, o) }.toSet()
        val data = dataset(triples)
        copyExactly(RdfStore(data), "${EX}copy") shouldBe triples.size
        namedGraph(data, "${EX}copy") shouldBe triples
    }

    test("a graph read exactly and written back by a rule is the same graph (Fuseki)") {
        Fuseki().use { fuseki ->
            val triples = nodes.mapIndexed { i, o -> Triple.create(subject(i), P, o) }.toSet()
            Txn.executeWrite(fuseki.dataset) { triples.forEach(fuseki.dataset.asDatasetGraph().defaultGraph::add) }
            copyExactly(fuseki.store, "${EX}copy") shouldBe triples.size
            namedGraph(fuseki.dataset, "${EX}copy") shouldBe triples
        }
    }

    test("random graphs read exactly and written back are the same graph") {
        var round = 0
        checkAll(PropTestConfig(seed = 20, iterations = 60), graphs) { triples ->
            val data = dataset(triples)
            val graph = "${EX}copy${round++}"
            copyExactly(RdfStore(data), graph)
            namedGraph(data, graph) shouldBe triples
        }
    }

    test("differential: two literals give the same term exactly when Jena says they are the same term") {
        checkAll(PropTestConfig(seed = 21, iterations = 2000), Arb.pair(literals, literals)) { (a, b) ->
            withClue("$a and $b") {
                (exact(a) == exact(b)) shouldBe (a == b)
                (exact(a) == exact(b)) shouldBe a.sameTermAs(b)
                either { exact(a).toNode() }.shouldBeRight() shouldBe a
            }
        }
    }

    test("differential: a literal survives a SPARQL round trip through Jena and kasp unchanged") {
        val data = dataset(emptyList())
        checkAll(PropTestConfig(seed = 22, iterations = 200), literals) { node ->
            val term = exact(node)
            // The term goes in as a query parameter and comes back as a solution.
            val answer = kasp {
                aspModule {
                    fromSparql(RdfStore(data), "SELECT ?v WHERE { }", "v", mapOf("v" to term), literals = LiteralMapping.Exact)
                }.solve().single()
            }
            answer.atoms("v").single().args shouldBe listOf(term)
        }
    }

    test("rules can use the language and the datatype, and join exact literals with each other and with numbers") {
        val turtle = """
            @prefix ex: <$EX> .
            @prefix xsd: <$XSD> .
            ex:cat ex:label "chat"@fr, "cat"@en, "Katze"@de .
            ex:dog ex:label "chien"@fr, "dog"@en .
            ex:cat ex:born "2020-05-01T08:00:00Z"^^xsd:dateTime ; ex:weight "4.5"^^xsd:decimal ; ex:legs 4 ; ex:indoor true .
            ex:dog ex:born "2018-03-12T09:30:00Z"^^xsd:dateTime ; ex:weight "30.0"^^xsd:decimal ; ex:legs 4 ; ex:indoor false .
            ex:thermo ex:reading "21.5"^^<$CELSIUS> .
            ex:cat ex:french "chat"@fr .
        """.trimIndent()
        Fuseki(turtle).use { fuseki ->
            val module = aspModule {
                fromGraph(fuseki.store, literals = LiteralMapping.Exact)
                +"""
                    label(S, L) :- triple(S, iri("${EX}label"), L).
                    french(S, T) :- label(S, lang(T, "fr")).
                    languages(S, N) :- label(S, _), N = #count { G : label(S, lang(_, G)) }.
                    born(S, D) :- triple(S, iri("${EX}born"), typed(D, iri("${XSD}dateTime"))).
                    decimal(S, typed(L, D)) :- triple(S, _, typed(L, D)), D = iri("${XSD}decimal").
                    quadruped(S) :- triple(S, iri("${EX}legs"), 4).
                    indoor(S) :- triple(S, iri("${EX}indoor"), true).
                    celsius(S, V) :- triple(S, _, typed(V, iri("$CELSIUS"))).
                    same(S) :- triple(S, iri("${EX}french"), L), label(S, L).
                """
            }
            val answer = kasp { module.solve().single() }
            fun args(predicate: String) = answer.atoms(predicate).map { it.args }
            val cat = Term.iri("${EX}cat")
            val dog = Term.iri("${EX}dog")
            args("french") shouldContainExactlyInAnyOrder listOf(listOf(cat, Term.Str("chat")), listOf(dog, Term.Str("chien")))
            args("languages") shouldContainExactlyInAnyOrder listOf(listOf(cat, Term.Num(3)), listOf(dog, Term.Num(2)))
            args("born") shouldContainExactlyInAnyOrder listOf(
                listOf(cat, Term.Str("2020-05-01T08:00:00Z")),
                listOf(dog, Term.Str("2018-03-12T09:30:00Z")),
            )
            args("decimal") shouldContainExactlyInAnyOrder listOf(
                listOf(cat, typed("4.5", XSD + "decimal")),
                listOf(dog, typed("30.0", XSD + "decimal")),
            )
            args("quadruped") shouldContainExactlyInAnyOrder listOf(listOf(cat), listOf(dog))
            args("indoor") shouldBe listOf(listOf(cat))
            args("celsius") shouldBe listOf(listOf(Term.iri("${EX}thermo"), Term.Str("21.5")))
            args("same") shouldBe listOf(listOf(cat))
        }
    }

    test("SPARQL FILTERs on language and datatype, and lang terms as query parameters") {
        val turtle = """
            @prefix ex: <$EX> .
            @prefix xsd: <$XSD> .
            ex:cat ex:label "chat"@fr, "cat"@en ; ex:born "2020-05-01T08:00:00Z"^^xsd:dateTime .
            ex:dog ex:label "chien"@fr, "dog"@en ; ex:born "2018-03-12"^^xsd:date .
        """.trimIndent()
        Fuseki(turtle).use { fuseki ->
            val module = aspModule {
                fromSparql(
                    fuseki.store,
                    "SELECT ?s ?l WHERE { ?s <${EX}label> ?l FILTER(langMatches(lang(?l), \"fr\")) }",
                    "fr",
                    literals = LiteralMapping.Exact,
                )
                fromSparql(
                    fuseki.store,
                    "SELECT ?s ?d WHERE { ?s <${EX}born> ?d FILTER(datatype(?d) = <${XSD}dateTime>) }",
                    "dated",
                    literals = LiteralMapping.Exact,
                )
                fromSparql(
                    fuseki.store,
                    "SELECT ?s WHERE { ?s <${EX}label> ?label }",
                    "called",
                    mapOf("label" to lang("dog", "en")),
                    literals = LiteralMapping.Exact,
                )
                +"both(S, F, D) :- fr(S, F), dated(S, D)."
            }
            val answer = kasp { module.solve().single() }
            answer.atoms("fr").map { it.args[1] } shouldContainExactlyInAnyOrder listOf(lang("chat", "fr"), lang("chien", "fr"))
            answer.atoms("both").map { it.args } shouldBe listOf(
                listOf(Term.iri("${EX}cat"), lang("chat", "fr"), typed("2020-05-01T08:00:00Z", XSD + "dateTime")),
            )
            answer.atoms("called").map { it.args } shouldBe listOf(listOf(Term.iri("${EX}dog")))
        }
    }

    test("toGraph writes lang and typed terms that rules build as literals with their tag and datatype") {
        val data = dataset(emptyList())
        val answer = kasp {
            aspModule {
                +"""
                    name(iri("${EX}cat"), lang("chat", "fr")).
                    name(iri("${EX}cat"), lang("cat", "en-GB")).
                    temp(iri("${EX}t"), typed("21.5", iri("$CELSIUS"))).
                    count(iri("${EX}t"), typed(N, iri("${XSD}int"))) :- N = 2 + 3.
                    out(S, P, O) :- name(S, O), P = iri("${EX}name").
                    out(S, P, O) :- temp(S, O), P = iri("${EX}temp").
                    out(S, P, O) :- count(S, O), P = iri("${EX}count").
                """
            }.solve().single()
        }
        kasp { answer.toGraph(RdfStore(data), "out", graph = "${EX}out") } shouldBe 4
        namedGraph(data, "${EX}out") shouldBe setOf(
            Triple.create(NodeFactory.createURI("${EX}cat"), NodeFactory.createURI("${EX}name"), NodeFactory.createLiteralLang("chat", "fr")),
            Triple.create(NodeFactory.createURI("${EX}cat"), NodeFactory.createURI("${EX}name"), NodeFactory.createLiteralLang("cat", "en-GB")),
            Triple.create(NodeFactory.createURI("${EX}t"), NodeFactory.createURI("${EX}temp"), lit("21.5", CELSIUS)),
            Triple.create(NodeFactory.createURI("${EX}t"), NodeFactory.createURI("${EX}count"), lit("5", XSDDatatype.XSDint)),
        )
    }

    test("malformed lang and typed terms are errors or, when they do not have the shape, string literals") {
        either { lang("chat", "not a tag").toNode() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
        either { lang("chat", "fr", "up").toNode() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
        either { typed("chat", "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString").toNode() }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
        val loose = Term.Fn(TYPED_LITERAL, listOf(Term.Str("5"), Term.Sym("int")))
        either { loose.toNode() }.shouldBeRight() shouldBe NodeFactory.createLiteralString("typed(\"5\",int)")
        val sym = Term.Fn(LANG_STRING, listOf(Term.Sym("chat"), Term.Str("fr")))
        either { sym.toNode() }.shouldBeRight() shouldBe NodeFactory.createLiteralString("lang(chat,\"fr\")")
    }

    test("push-down narrows a read to the literal of a lang or typed constant") {
        val query = QueryFactory.create("SELECT ?s ?p ?o WHERE { ?s ?p ?o }")
        val module = aspModule {
            pushDown = true
            fromGraph(RdfStore(dataset(pushDownGraph)), literals = LiteralMapping.Exact)
            +"#show r/1. r(S) :- triple(S, _, lang(\"chat\", \"fr\"))."
        }
        val narrowed = narrowed(query, kasp { module.selection("triple", 3) }).shouldBeSome()
        narrowed.toString() shouldContain "sameTerm(?o, \"chat\"@fr)"
        answers(module, pushDown = true) shouldBe setOf("r(iri(\"${EX}s0\"))")
    }

    test("the answer sets are the same with and without push-down, with exact literals") {
        var narrowedReads = 0
        val programs = arbitrary {
            val rules = Arb.list(Arb.of(constants), 1..3).bind().map { "r(S) :- triple(S, _, $it)." }
            (if (Arb.boolean().bind()) "#show r/1.\n" else "") + rules.joinToString("\n")
        }
        checkAll(PropTestConfig(seed = 23, iterations = 150), programs) { program ->
            val module = aspModule {
                fromGraph(RdfStore(dataset(pushDownGraph)), literals = LiteralMapping.Exact)
                +program
            }
            module.pushDown = true
            if (kasp { module.selection("triple", 3) } is Selection.AnyOf) narrowedReads++
            withClue(program) { answers(module, pushDown = true) shouldBe answers(module, pushDown = false) }
        }
        withClue("programs whose reads were narrowed") { narrowedReads shouldBeGreaterThan 30 }
    }
})
