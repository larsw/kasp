package io.kasp.rdf

import io.kasp.AspModule
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.module.ArgumentCondition
import io.kasp.module.Selection
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeNone
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.of
import io.kotest.property.checkAll
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.Dataset
import org.apache.jena.query.DatasetFactory
import org.apache.jena.query.Query
import org.apache.jena.query.QueryExecutionFactory
import org.apache.jena.query.QueryFactory
import org.apache.jena.query.Syntax

private const val EX = "http://example.org/"

private fun lit(lexical: String, type: XSDDatatype): Node = NodeFactory.createLiteralDT(lexical, type)

/**
 * Objects that are easy to map wrongly: numbers in several datatypes and lexical forms (also
 * ill-formed ones that kasp still reads as numbers), strings that read as numbers or symbols,
 * language-tagged strings, booleans written as 1/0, IRIs, blank nodes and other literals.
 */
private val objects: List<Node> = listOf(
    lit("7", XSDDatatype.XSDinteger), lit("07", XSDDatatype.XSDinteger), lit(" 7", XSDDatatype.XSDinteger),
    lit("7.0", XSDDatatype.XSDdecimal), lit("7.5", XSDDatatype.XSDdecimal), lit("7", XSDDatatype.XSDint),
    lit("300", XSDDatatype.XSDunsignedByte), lit("+300", XSDDatatype.XSDunsignedByte), lit(" +7 ", XSDDatatype.XSDbyte), lit("7", XSDDatatype.XSDdouble), lit("-2", XSDDatatype.XSDinteger),
    NodeFactory.createLiteralString("7"), NodeFactory.createLiteralLang("7", "en"), NodeFactory.createLiteralString("07"),
    NodeFactory.createLiteralString("sales"), NodeFactory.createLiteralLang("sales", "en"), NodeFactory.createLiteralString("Sales"),
    NodeFactory.createLiteralString("x y"), NodeFactory.createLiteralString("true"), NodeFactory.createLiteralString("null"),
    lit("true", XSDDatatype.XSDboolean), lit("1", XSDDatatype.XSDboolean), lit("0", XSDDatatype.XSDboolean),
    lit("2026-12-17", XSDDatatype.XSDdate), lit("sales", XSDDatatype.XSDtoken),
    NodeFactory.createURI(EX + "a"), NodeFactory.createURI(EX + "b"), NodeFactory.createBlankNode("n1"),
)

private val properties: List<Node> = listOf("p", "q", "r").map { NodeFactory.createURI(EX + it) }

private val graphs: Arb<List<Triple>> = Arb.list(
    arbitrary {
        Triple.create(NodeFactory.createURI(EX + "s" + Arb.int(0..5).bind()), Arb.of(properties).bind(), Arb.of(objects).bind())
    },
    0..30,
)

/** Constants that rules compare objects with, including ones that no node gives. */
private val constants = listOf(
    "7", "-2", "300", "sales", "\"Sales\"", "\"x y\"", "\"7\"", "\"7.5\"", "\"2026-12-17\"", "true", "false", "null",
    "iri(\"${EX}a\")", "iri(\"${EX}zzz\")", "bnode(\"n1\")", "\"sales\"",
)

private val propertyConstants = listOf("iri(\"${EX}p\")", "iri(\"${EX}q\")", "iri(\"${EX}nope\")", "\"p\"")

private val uses: Arb<String> = arbitrary {
    when (Arb.int(0..14).bind()) {
        0 -> "r(S) :- triple(S, _, _)."
        1 -> "r(S) :- s(S), not triple(S, iri(\"${EX}p\"), 7). s(iri(\"${EX}s1\"))."
        else -> {
            val p = Arb.of(propertyConstants + "P").bind()
            val o = Arb.of(constants + listOf("O", "O", "O")).bind()
            val comparison = if (o == "O" && Arb.boolean().bind()) ", O ${Arb.of("=", "=", "!=", ">").bind()} ${Arb.of(constants).bind()}" else ""
            "r(S) :- triple(S, $p, $o)$comparison."
        }
    }
}

private val programs: Arb<String> = arbitrary {
    val show = Arb.of("#show r/1.", "#show r/1.", "#show r/1.", "").bind()
    show + "\n" + Arb.list(uses, 1..3).bind().joinToString("\n")
}

/** The graph query, and queries that take the subquery path (ORDER BY with LIMIT) and an OPTIONAL. */
private val queries = listOf(
    "SELECT ?s ?p ?o WHERE { ?s ?p ?o }",
    "SELECT ?s ?p ?o WHERE { ?s ?p ?o } ORDER BY ?s ?p ?o LIMIT 20",
    "SELECT ?s ?p ?o WHERE { ?s ?any ?x OPTIONAL { ?s ?p ?o FILTER(?p != <${EX}r>) } }",
)

private fun dataset(triples: List<Triple>): Dataset = DatasetFactory.create().apply {
    triples.forEach { defaultModel.graph.add(it) }
}

private fun solutions(dataset: Dataset, query: Query): Int =
    QueryExecutionFactory.create(query, dataset).use { e -> e.execSelect().asSequence().count() }

private fun answers(module: AspModule, pushDown: Boolean): Set<String> {
    module.pushDown = pushDown
    return kasp { module.solve().map { it.toString() }.toSet() }
}

private fun eq(position: Int, value: Term) = ArgumentCondition(position, CmpOp.EQ, value)

/** The SPARQL push-down: generated queries, and the same answer sets with and without it. */
internal class RdfPushDownSpec : FunSpec({

    test("the answer sets are the same with and without push-down") {
        var narrowed = 0
        checkAll(300, PropTestConfig(seed = 19), graphs, programs, Arb.of(queries)) { triples, program, query ->
            val store = RdfStore(dataset(triples))
            val module = aspModule {
                pushDown = true
                fromSparql(store, query, "triple")
                +program
            }
            if (kasp { module.selection("triple", 3) } is Selection.AnyOf) narrowed++
            withClue("triples $triples\nquery $query\nprogram:\n$program") {
                answers(module, pushDown = true) shouldBe answers(module, pushDown = false)
            }
        }
        withClue("programs whose reads were narrowed") { narrowed shouldBeGreaterThan 100 }
    }

    test("a constant property narrows the graph pattern, and fewer solutions are read") {
        val triples = (0 until 1000).map { i ->
            Triple.create(NodeFactory.createURI(EX + "s$i"), properties[i % 3], lit("$i", XSDDatatype.XSDinteger))
        }
        val data = dataset(triples)
        val store = RdfStore(data)
        val module = aspModule {
            pushDown = true
            fromGraph(store)
            +"#show r/1. r(S) :- triple(S, iri(\"${EX}q\"), O), O = 7."
        }
        val selection = kasp { module.selection("triple", 3) }
        selection shouldBe Selection.AnyOf(listOf(listOf(eq(1, Term.iri(EX + "q")), eq(2, Term.Num(7)))))
        val plain = QueryFactory.create("SELECT ?s ?p ?o WHERE { ?s ?p ?o }")
        val query = narrowed(plain, selection).shouldBeSome()
        query.toString() shouldContain "sameTerm(?p, <${EX}q>)"
        solutions(data, plain) shouldBe 1000
        solutions(data, query) shouldBe 1
        answers(module, pushDown = true) shouldBe setOf("r(iri(\"${EX}s7\"))")
    }

    test("numbers in any datatype and lexical form, also ill-formed ones kasp reads as numbers, are kept") {
        val numbers = listOf(
            lit("300", XSDDatatype.XSDinteger), lit("0300", XSDDatatype.XSDinteger), lit("300.0", XSDDatatype.XSDdecimal),
            lit("+300", XSDDatatype.XSDinteger), lit(" 300 ", XSDDatatype.XSDbyte), NodeFactory.createLiteralString("300"),
            NodeFactory.createLiteralLang("300", "en"), lit("300", XSDDatatype.XSDdouble), NodeFactory.createLiteralString("0300"),
        )
        val data = dataset(numbers.mapIndexed { i, o -> Triple.create(NodeFactory.createURI(EX + "s$i"), properties[0], o) })
        val module = aspModule {
            fromGraph(RdfStore(data))
            +"#show r/1. r(S) :- triple(S, P, 300)."
        }
        val expected = answers(module, pushDown = false)
        withClue(expected) { expected.single().split(" ").size shouldBe 6 }
        answers(module, pushDown = true) shouldBe expected
    }

    test("queries that a filter would change are wrapped as a subquery") {
        val limited = QueryFactory.create("SELECT ?s ?o WHERE { ?s ?p ?o } ORDER BY ?s LIMIT 5", Syntax.syntaxARQ)
        val wrapped = narrowed(limited, Selection.AnyOf(listOf(listOf(eq(1, Term.Sym("sales")))))).shouldBeSome()
        wrapped.toString().replace(Regex("\\s+"), " ") shouldContain "{ { SELECT ?s ?o WHERE { ?s ?p ?o } ORDER BY ?s LIMIT 5 } FILTER ( str(?o) = \"sales\" ) }"
        wrapped.resultVars shouldBe listOf("s", "o")
    }

    test("conditions without a SPARQL form are not pushed; no alternatives read nothing") {
        val graph = QueryFactory.create("SELECT ?s ?p ?o WHERE { ?s ?p ?o }")
        narrowed(graph, Selection.AnyOf(listOf(listOf(ArgumentCondition(2, CmpOp.GT, Term.Num(1)))))).shouldBeNone()
        narrowed(graph, Selection.AnyOf(listOf(listOf(eq(2, Term.TRUE))))).shouldBeNone()
        narrowed(graph, Selection.AnyOf(listOf(listOf(eq(2, Term.Sym("null")))))).shouldBeNone()
        narrowed(graph, Selection.All).shouldBeNone()
        narrowed(graph, Selection.AnyOf(emptyList())).shouldBeSome().toString() shouldContain "FILTER ( false )"
    }

    test("parameters are substituted in narrowed queries, also inside a subquery") {
        val data = dataset(
            listOf(
                Triple.create(NodeFactory.createURI(EX + "a"), properties[0], NodeFactory.createLiteralString("sales")),
                Triple.create(NodeFactory.createURI(EX + "b"), properties[0], NodeFactory.createLiteralString("hr")),
                Triple.create(NodeFactory.createURI(EX + "c"), properties[1], NodeFactory.createLiteralString("sales")),
            ),
        )
        val module = aspModule {
            fromSparql(RdfStore(data), "SELECT ?s ?o WHERE { ?s ?prop ?o } ORDER BY ?s LIMIT 10", "dept", mapOf("prop" to java.net.URI(EX + "p")))
            +"#show r/1. r(S) :- dept(S, sales)."
        }
        answers(module, pushDown = true) shouldBe setOf("r(iri(\"${EX}a\"))")
        answers(module, pushDown = false) shouldBe setOf("r(iri(\"${EX}a\"))")
    }

    test("a shown relation, or one switched off per source, is read whole") {
        val module = aspModule {
            pushDown = true
            fromGraph(RdfStore(DatasetFactory.create()), pushDown = false)
            +"#show r/1. r(S) :- triple(S, iri(\"${EX}q\"), _)."
        }
        // The selection is still computed; the source just does not use it.
        kasp { module.selection("triple", 3) } shouldBe Selection.AnyOf(listOf(listOf(eq(1, Term.iri(EX + "q")))))
        val shown = aspModule { +"r(S) :- triple(S, iri(\"${EX}q\"), _)." }
        kasp { shown.selection("triple", 3) } shouldBe Selection.All
    }
})
