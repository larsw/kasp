package io.kasp.rdf

import io.kasp.aspModule
import io.kasp.kasp
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.system.Txn

/**
 * Review of #20: LiteralMapping.Exact promises that a graph read and written back with toGraph
 * is the same graph. Over a SPARQL endpoint, toGraph sends INSERT DATA text, and Jena's
 * formatter abbreviates some ill-formed xsd:decimal literals to bare numbers: "1.5E300" comes
 * back as an xsd:double, and "1." makes the update a syntax error (400 Bad Request).
 */
internal class RdfRemoteRoundTripSpec : FunSpec({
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
