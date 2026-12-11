package io.kasp.rdf

import arrow.core.raise.either
import io.kasp.KaspError
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.pattern
import io.kotest.property.arbitrary.set
import io.kotest.property.arbitrary.string
import io.kotest.property.arbitrary.stringPattern
import io.kotest.property.checkAll
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.DatasetFactory
import org.apache.jena.sparql.graph.GraphFactory
import org.apache.jena.system.Txn

private const val BASE = "http://example.org/p/"
private val INTEGER = Regex("-?(0|[1-9][0-9]*)")

private val iris: Arb<Term> = Arb.stringPattern("[a-z][a-z0-9/_-]{0,12}").map { Term.iri(BASE + it) }

/** Ground terms with an RDF form (everything except `null`). */
private val terms: Arb<Term> = Arb.choice(
    iris,
    Arb.long().map(Term::Num),
    Arb.string(0..12).map(Term::Str),
    Arb.pattern("[a-z][A-Za-z0-9_]{0,8}").map(Term::Sym).map { if (it.name == "null" || it.name == "not") Term.Sym("x") else it },
    Arb.boolean().map { if (it) Term.TRUE else Term.FALSE },
    Arb.pattern("[A-Za-z][A-Za-z0-9]{0,8}").map { Term.Fn(BNODE, listOf(Term.Str(it))) },
    Arb.bind(iris, iris, Arb.long()) { s, p, o -> Term.Fn(TRIPLE_TERM, listOf(s, p, Term.Num(o))) },
)

/** What a term looks like after the way to RDF and back: strings follow the object mapping. */
private fun normalized(term: Term): Term = when (term) {
    is Term.Str -> Term.fromText(term.value)
    is Term.Sym -> Term.fromText(term.name)
    else -> term
}

/** Objects of generated triples: IRIs, integers, and strings that do not read as integers. */
private val objects: Arb<Node> = Arb.choice(
    Arb.int(0..9).map { NodeFactory.createURI("${BASE}o$it") },
    Arb.long().map { NodeFactory.createLiteralDT(it.toString(), XSDDatatype.XSDinteger) },
    Arb.string(0..10).map { if (INTEGER.matches(it)) "s$it" else it }.map(NodeFactory::createLiteralString),
)

private val triples: Arb<Set<Triple>> = Arb.set(
    Arb.bind(Arb.int(0..4), Arb.of("a", "b", "c"), objects) { s, p, o ->
        Triple.create(NodeFactory.createURI("${BASE}s$s"), NodeFactory.createURI("$BASE$p"), o)
    },
    0..15,
)

/** Writes [triples] to the default graph, copies them with a rule into a named graph, and returns that graph's triples. */
private fun roundTrip(store: RdfStore, write: (Set<Triple>) -> Unit, read: (String) -> Set<Triple>, triples: Set<Triple>, graph: String): Set<Triple> {
    write(triples)
    val answer = kasp {
        aspModule {
            fromGraph(store)
            +"copy(S, P, O) :- triple(S, P, O)."
        }.solve().single()
    }
    kasp { answer.toGraph(store, "copy", graph = graph) } shouldBe triples.size
    return read(graph)
}

@OptIn(ExperimentalKotest::class)
internal class RdfPropertySpec : FunSpec({

    test("ground terms survive the way to an RDF node and back, up to the string rules of the object mapping") {
        checkAll(PropTestConfig(seed = 1), terms) { term ->
            either { term.toNode() }.shouldBeRight().toTerm() shouldBe normalized(term)
        }
    }

    test("integer and string literals survive the way to a term and back") {
        checkAll(PropTestConfig(seed = 2), objects) { node ->
            either { node.toTerm().toNode() }.shouldBeRight() shouldBe node
        }
    }

    test("a graph copied by a rule into a named graph is the same graph (local dataset)") {
        var round = 0
        checkAll(PropTestConfig(seed = 3, iterations = 50), triples) { triples ->
            val dataset = DatasetFactory.createTxnMem()
            val graph = "${BASE}copy${round++}"
            val copy = roundTrip(
                RdfStore(dataset),
                { ts -> Txn.executeWrite(dataset) { ts.forEach(dataset.asDatasetGraph().defaultGraph::add) } },
                { g -> Txn.calculateRead(dataset) { dataset.asDatasetGraph().getGraph(NodeFactory.createURI(g)).find().toSet() } },
                triples,
                graph,
            )
            copy shouldBe triples
        }
    }

    test("a graph copied by a rule into a named graph is the same graph (Fuseki)") {
        Fuseki().use { fuseki ->
            var round = 0
            checkAll(PropTestConfig(seed = 4, iterations = 15), triples) { triples ->
                val graph = "${BASE}copy${round++}"
                val dsg = fuseki.dataset.asDatasetGraph()
                val copy = roundTrip(
                    fuseki.store,
                    { ts -> Txn.executeWrite(fuseki.dataset) { dsg.defaultGraph.clear(); ts.forEach(dsg.defaultGraph::add) } },
                    { g -> Txn.calculateRead(fuseki.dataset) { dsg.getGraph(NodeFactory.createURI(g)).find().toSet() } },
                    triples,
                    graph,
                )
                val expected = GraphFactory.createDefaultGraph().apply { triples.forEach(::add) }
                val actual = GraphFactory.createDefaultGraph().apply { copy.forEach(::add) }
                actual.isIsomorphicWith(expected) shouldBe true
            }
        }
    }

    test("fromSparql never throws: any query text either works or is a DatabaseError") {
        val dataset = DatasetFactory.createTxnMem()
        checkAll(PropTestConfig(seed = 5, iterations = 200), Arb.choice(Arb.string(0..40), Arb.of("SELECT", "SELECT ?x WHERE {", "ASK {}", "SELECT * {}"))) { text ->
            either { aspModule { fromSparql(RdfStore(dataset), text, "p") }.solve().toList() }
                .fold({ it.shouldBeInstanceOf<KaspError.DatabaseError>() }, { })
        }
    }
})
