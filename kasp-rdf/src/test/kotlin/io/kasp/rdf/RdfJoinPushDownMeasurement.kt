package io.kasp.rdf

import io.kasp.AspModule
import io.kasp.aspModule
import io.kasp.kasp
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.DatasetFactory
import org.apache.jena.query.QueryExecution
import org.apache.jena.query.QueryExecutionBuilder
import org.apache.jena.query.ResultSet
import org.apache.jena.rdfconnection.RDFConnection
import org.apache.jena.system.Txn
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy

private const val EX = "http://example.org/"

/** A store that counts the solutions read through it. */
private class Counting(private val target: RdfStore) : RdfStore {
    var solutions = 0L

    override fun connect(): RDFConnection = wrap(RDFConnection::class.java, target.connect())

    private fun <T : Any> wrap(iface: Class<T>, value: T): T = iface.cast(
        Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { self, method, args ->
            val result = try {
                method.invoke(value, *args.orEmpty())
            } catch (e: InvocationTargetException) {
                throw e.targetException
            }
            if (iface == ResultSet::class.java && method.name in setOf("next", "nextSolution", "nextBinding")) solutions++
            @Suppress("UNCHECKED_CAST")
            when {
                result === value -> self
                method.returnType in WRAPPED -> wrap(method.returnType as Class<Any>, result)
                else -> result
            }
        },
    )

    private companion object {
        val WRAPPED = setOf(QueryExecutionBuilder::class.java, QueryExecution::class.java, ResultSet::class.java)
    }
}

/**
 * Solutions read and wall time of the join push-down on a local Jena dataset with 100,000
 * member triples, with push-down off, with selections only, and with semi-joins. Not a test: run
 * with `mvn test -pl kasp-rdf -am -Dtest=RdfJoinPushDownMeasurement -Dkasp.measure=true
 * -Dsurefire.failIfNoSpecifiedTests=false`.
 */
internal class RdfJoinPushDownMeasurement : FunSpec({
    val enabled = System.getProperty("kasp.measure") == "true"

    test("join push-down on 100,000 triples").config(enabled = enabled) {
        val data = DatasetFactory.create()
        val graph = data.defaultModel.graph
        fun iri(name: String) = NodeFactory.createURI(EX + name)
        for (i in 0 until 100_000) graph.add(Triple.create(iri("s$i"), iri("dept"), NodeFactory.createLiteralDT("${i % 1000}", XSDDatatype.XSDinteger)))
        for (d in 0 until 1000) graph.add(Triple.create(iri("d$d"), iri("name"), NodeFactory.createLiteralString(if (d % 100 == 0) "sales" else "dept$d")))
        for (d in 0 until 1000) graph.add(Triple.create(iri("d$d"), iri("number"), NodeFactory.createLiteralDT("$d", XSDDatatype.XSDinteger)))
        val fuseki = Fuseki()
        Txn.executeWrite(fuseki.dataset) { fuseki.dataset.defaultModel.graph.let { g -> graph.find().forEach(g::add) } }
        for ((where, base) in listOf("local dataset" to RdfStore(data), "Fuseki on localhost" to fuseki.store)) {
        val store = Counting(base)

        val cases = listOf(
            "star join, selective dimension" to "#show m/1. m(S) :- member(S, N), number(D, N), name(D, sales).",
            "join with 50 in-memory values" to "#show m/1. m(S) :- member(S, N), wanted(N).",
            "join, dimension not filtered" to "#show m/1. m(S) :- member(S, N), number(_, N).",
        )
        val sources = listOf("member" to "dept", "number" to "number", "name" to "name")
        for ((name, program) in cases) {
            fun module(mode: String): AspModule = aspModule {
                for ((predicate, property) in sources) fromSparql(store, "SELECT ?s ?o WHERE { ?s <$EX$property> ?o }", predicate)
                input("wanted", (0 until 50).map { it * 20 })
                +program
                pushDown = mode != "OFF"
            }.also { if (mode == "SELECTIONS") it.joinValuesLimit = 0 }
            val modes = listOf("OFF", "SELECTIONS", "JOINS")
            val modules = modes.associateWith(::module)
            val runs = (0 until 9).flatMap { run ->
                modes.map { mode ->
                    System.gc()
                    store.solutions = 0
                    val start = System.nanoTime()
                    val first = kasp { modules.getValue(mode).solve().first() }
                    Triple(mode, run, Triple(System.nanoTime() - start, store.solutions, first.toString().length))
                }
            }
            val results = modes.associateWith { mode ->
                val mine = runs.filter { it.first == mode && it.second >= 3 }.map { it.third }
                Triple(mine.map { it.first }.sorted()[mine.size / 2] / 1_000_000.0, mine.last().second, mine.last().third)
            }
            results.values.map { it.third }.distinct().size shouldBe 1
                println("MEASURE $where, $name: " + results.entries.joinToString("; ") { (mode, r) -> "%s %,d solutions %.1f ms".format(mode, r.second, r.first) })
        }
        }
        fuseki.close()
    }
})
