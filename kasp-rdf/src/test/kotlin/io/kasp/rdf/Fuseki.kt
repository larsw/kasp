package io.kasp.rdf

import org.apache.jena.fuseki.main.FusekiServer
import org.apache.jena.query.Dataset
import org.apache.jena.query.DatasetFactory
import org.apache.jena.rdfconnection.RDFConnection
import org.apache.jena.riot.Lang
import org.apache.jena.riot.RDFParser
import org.apache.jena.system.Txn

/**
 * An embedded Fuseki server on localhost (a free port by default), serving one in-memory dataset loaded from
 * [trig] (TriG, so tests can use named graphs) at [path] for queries and updates, and the same
 * dataset read-only at `/ro`.
 */
internal class Fuseki(trig: String = "", port: Int = 0, path: String = "/ds") : AutoCloseable {
    val dataset: Dataset = DatasetFactory.createTxnMem().also { ds ->
        Txn.executeWrite(ds) { RDFParser.fromString(trig, Lang.TRIG).parse(ds) }
    }

    private val server: FusekiServer = FusekiServer.create()
        .port(port)
        .loopback(true)
        .add(path, dataset)
        .add("/ro", dataset, false)
        .build()
        .start()

    val url: String = server.datasetURL(path)
    val readOnlyUrl: String = server.datasetURL("/ro")
    val store: RdfStore = RdfStore(url)

    /** Runs a SELECT query directly on the dataset and returns the rows as variable -> lexical value. */
    fun select(query: String): List<Map<String, String>> =
        RDFConnection.connect(dataset).use { c ->
            c.query(query).use { qe ->
                qe.execSelect().asSequence().map { row ->
                    row.varNames().asSequence().associateWith { v -> row.get(v).let { it.toString() } }
                }.toList()
            }
        }

    fun ask(query: String): Boolean = RDFConnection.connect(dataset).use { c -> c.queryAsk(query) }

    fun join() = server.join()

    override fun close() = server.stop()

    companion object {
        fun resource(name: String): String =
            checkNotNull(Fuseki::class.java.getResource("/$name")) { "missing test resource $name" }.readText()
    }
}
