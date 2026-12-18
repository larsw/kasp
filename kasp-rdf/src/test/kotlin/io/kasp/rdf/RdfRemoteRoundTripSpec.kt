package io.kasp.rdf

import io.kasp.aspModule
import io.kasp.kasp
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.element
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.pattern
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll
import org.apache.jena.datatypes.TypeMapper
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.Dataset
import org.apache.jena.query.DatasetFactory
import org.apache.jena.system.Txn

/**
 * Review of #20: LiteralMapping.Exact promises that a graph read and written back with toGraph
 * is the same graph. Over a SPARQL endpoint, toGraph sends INSERT DATA text, and Jena's
 * formatter abbreviates some ill-formed xsd:decimal literals to bare numbers: "1.5E300" comes
 * back as an xsd:double, and "1." makes the update a syntax error (400 Bad Request).
 */
internal class RdfRemoteRoundTripSpec : FunSpec({
    // Every literal kind, written back in full explicit form (datatype IRI, language tag and
    // base direction, escaped lexical form), whichever way the update reaches the store.
    val fuseki = Fuseki()
    afterSpec { fuseki.close() }
    val local = DatasetFactory.createTxnMem()

    listOf("a remote Fuseki endpoint" to (fuseki.dataset to fuseki.store), "a local dataset" to (local to RdfStore(local)))
        .forEach { (where, target) ->
            val (dataset, store) = target
            test("random literals read exactly and written back to $where are the same literals") {
                var round = 0
                checkAll(PropTestConfig(seed = 20, iterations = 60), literalBatches) { literals ->
                    val source = NodeFactory.createURI("http://example.org/src/${round}")
                    val copy = NodeFactory.createURI("http://example.org/copy/${round++}")
                    val triples = literals.mapIndexed { i, o ->
                        Triple.create(NodeFactory.createURI("http://example.org/s$i"), NodeFactory.createURI("http://example.org/p"), o)
                    }.toSet()
                    Txn.executeWrite(dataset) { triples.forEach { dataset.asDatasetGraph().getGraph(source).add(it) } }
                    kasp {
                        aspModule {
                            fromGraph(store, graph = source.uri, literals = LiteralMapping.Exact)
                            +"copy(S, P, O) :- triple(S, P, O)."
                        }.solve().single().toGraph(store, "copy", graph = copy.uri)
                    }
                    Txn.calculateRead(dataset) { dataset.asDatasetGraph().getGraph(copy).find().toSet() } shouldBe triples
                }
            }
        }

    listOf("1.5E300", "1.").forEach { lexical ->
        test("an ill-formed xsd:decimal \"$lexical\" read exactly and written back to Fuseki is the same literal") {
            Fuseki().use { fuseki ->
                val triple = Triple.create(
                    NodeFactory.createURI("http://example.org/s"),
                    NodeFactory.createURI("http://example.org/p"),
                    NodeFactory.createLiteralDT(lexical, XSDDatatype.XSDdecimal),
                )
                Txn.executeWrite(fuseki.dataset) { fuseki.dataset.asDatasetGraph().defaultGraph.add(triple) }
                kasp {
                    aspModule {
                        fromGraph(fuseki.store, literals = LiteralMapping.Exact)
                        +"copy(S, P, O) :- triple(S, P, O)."
                    }.solve().single().toGraph(fuseki.store, "copy", graph = "http://example.org/copy")
                }
                val copy = Txn.calculateRead(fuseki.dataset) {
                    fuseki.dataset.asDatasetGraph().getGraph(NodeFactory.createURI("http://example.org/copy")).find().toSet()
                }
                copy shouldBe setOf(triple)
            }
        }
    }
})

private val tricky = listOf("1.5E300", "1.", ".5", "+1", "007", "1e5", "-0", "INF", "NaN", "abc", "", " 1 ", "2024-02-30", "true", "1", "0x1F")
private val alphabet = ('a'..'f') + ('0'..'9') + listOf(
    ' ', '"', '\\', '\n', '\r', '\t', '\'', '<', '>', '{', '}', '#', '.', '^', '@', '\u0001', '\u007f', '\u00a0', 'é', '日',
)
private val lexicalForms: Arb<String> = Arb.choice(
    Arb.element(tricky),
    Arb.list(Arb.element(alphabet), 0..10).map { it.joinToString("") },
    Arb.list(Arb.element(alphabet), 0..4).map { it.joinToString("") + "\uD83D\uDE00" },
    Arb.string(0..8),
)
private val datatypes: Arb<String> = Arb.of(
    listOf(
        XSDDatatype.XSDdecimal, XSDDatatype.XSDdouble, XSDDatatype.XSDfloat, XSDDatatype.XSDinteger, XSDDatatype.XSDint,
        XSDDatatype.XSDlong, XSDDatatype.XSDboolean, XSDDatatype.XSDdate, XSDDatatype.XSDdateTime, XSDDatatype.XSDhexBinary,
        XSDDatatype.XSDanyURI, XSDDatatype.XSDstring, XSDDatatype.XSDtoken,
    ).map { it.uri } + listOf("http://example.org/dt/celsius", "http://example.org/dt/odd#x"),
)
private val languageTags: Arb<String> = Arb.of("en", "fr-CA", "de-DE-1996", "ar", "zh-Hant-TW")
private val directions: Arb<String?> = Arb.of(null, "ltr", "rtl")

/** Number-like lexical forms, well-formed or not, for the numeric datatypes where formatters abbreviate. */
private val numericLexicals: Arb<String> = Arb.pattern("[+-]?[0-9]{0,3}[.]?[0-9]{0,3}([eE][+-]?[0-9]{1,3})?")
private val numericDatatypes: Arb<String> = Arb.of(
    listOf(XSDDatatype.XSDdecimal, XSDDatatype.XSDdouble, XSDDatatype.XSDfloat, XSDDatatype.XSDinteger).map { it.uri },
)

private val literals: Arb<Node> = Arb.choice(
    Arb.bind(numericLexicals, numericDatatypes) { lexical, datatype ->
        NodeFactory.createLiteralDT(lexical, TypeMapper.getInstance().getSafeTypeByName(datatype))
    },
    Arb.bind(lexicalForms, datatypes) { lexical, datatype ->
        NodeFactory.createLiteralDT(lexical, TypeMapper.getInstance().getSafeTypeByName(datatype))
    },
    Arb.bind(lexicalForms, languageTags, directions) { text, tag, direction ->
        direction?.let { NodeFactory.createLiteralDirLang(text, tag, it) } ?: NodeFactory.createLiteralLang(text, tag)
    },
)

private val literalBatches: Arb<List<Node>> = Arb.list(literals, 1..8)
