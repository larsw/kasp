package io.kasp.rdf.demo

import arrow.core.raise.Raise
import io.kasp.AnswerSet
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.rdf.Fuseki
import io.kasp.rdf.RdfStore
import io.kasp.rdf.fromSparql
import io.kasp.rdf.toGraph
import org.apache.jena.rdfconnection.RDFConnection

/*
 * Map coloring over a Fuseki dataset: kasp reads the countries of South America and their
 * borders with SPARQL, colors the map with four colors so that no neighbors share one, uses
 * yellow as rarely as possible, and writes the coloring back into a named graph.
 *
 *   scripts/fuseki-demo.sh            run once and print the coloring
 *   scripts/fuseki-demo.sh --serve    keep Fuseki running on http://localhost:3030/geo
 */

internal const val GEO = "http://example.org/geo#"
internal const val COLORING = "http://example.org/geo/coloring"

private const val PREFIXES = "PREFIX geo: <$GEO> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>\n"

/** Colors the map in [store] and writes `country geo:color "color"` triples to the graph [COLORING]. */
context(_: Raise<KaspError>)
internal fun colorMap(store: RdfStore): AnswerSet {
    val module = aspModule("coloring") {
        fromSparql(store, "$PREFIXES SELECT ?country WHERE { ?country a geo:Country }", "country")
        fromSparql(store, "$PREFIXES SELECT ?a ?b WHERE { ?a geo:borders ?b }", "border")
        +"""
            color(red). color(green). color(blue). color(yellow).
            neighbors(A, B) :- border(A, B).
            neighbors(B, A) :- border(A, B).

            1 { paint(C, K) : color(K) } 1 :- country(C).
            :- neighbors(A, B), paint(A, K), paint(B, K).
            :~ paint(C, yellow). [1@1, C]
        """
    }
    val answer = module.solve(SolveOptions(models = 1)).single()
    answer.toGraph(store, "paint", property = "${GEO}color", graph = COLORING)
    return answer
}

/** The coloring as stored in Fuseki: country label -> color, read back with SPARQL. */
internal fun storedColoring(endpoint: String): Map<String, String> =
    RDFConnection.connect(endpoint).use { c ->
        c.query("$PREFIXES SELECT ?name ?color WHERE { ?c rdfs:label ?name GRAPH <$COLORING> { ?c geo:color ?color } }").use { qe ->
            qe.execSelect().asSequence().associate { it.getLiteral("name").string to it.getLiteral("color").string }
        }
    }

internal fun main(args: Array<String>) {
    val serve = "--serve" in args
    val port = args.indexOf("--port").takeIf { it >= 0 }?.let { args[it + 1].toInt() } ?: 3030
    val fuseki = Fuseki(Fuseki.resource("south-america.ttl"), port, path = "/geo")
    try {
        val answer = kasp { colorMap(fuseki.store) }
        val coloring = storedColoring(fuseki.url)
        println("Coloring written to <$COLORING> in ${fuseki.url}:\n")
        coloring.toSortedMap().forEach { (country, color) -> println("  %-14s %s".format(country, color)) }
        println("\nCountries painted yellow: ${answer.cost.singleOrNull()?.value ?: 0}")
        if (serve) {
            println("\nFuseki is serving ${fuseki.url} (Ctrl-C to stop). Try:")
            println("  curl -s ${fuseki.url} --data-urlencode 'query=SELECT * WHERE { GRAPH <$COLORING> { ?c ?p ?o } }'")
            fuseki.join()
        }
    } finally {
        if (!serve) fuseki.close()
    }
}
