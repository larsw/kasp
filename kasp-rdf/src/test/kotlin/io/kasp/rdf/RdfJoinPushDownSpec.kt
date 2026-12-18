package io.kasp.rdf

import io.kasp.AspModule
import io.kasp.aspModule
import io.kasp.kasp
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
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
import org.apache.jena.query.QueryExecutionBuilder
import org.apache.jena.rdfconnection.RDFConnection
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy

/** Number of random cases; `-Dkasp.joinFuzz=10000` for a longer run. */
private val CASES = System.getProperty("kasp.joinFuzz")?.toIntOrNull() ?: 1500

private const val EX = "http://example.org/"
private const val XSD = "http://www.w3.org/2001/XMLSchema#"

private fun lit(lexical: String, type: XSDDatatype): Node = NodeFactory.createLiteralDT(lexical, type)

private fun iri(name: String): Node = NodeFactory.createURI(EX + name)

/**
 * Objects that give the same term under LiteralMapping.Plain but not under Exact (7 in several
 * datatypes and lexical forms, "7" with and without a language tag), language-tagged strings,
 * booleans written as 1, IRIs that are also subjects (so that joins on IRIs match), and blank nodes.
 */
private val objects: List<Node> = listOf(
    lit("7", XSDDatatype.XSDinteger), lit("07", XSDDatatype.XSDinteger), lit("7.0", XSDDatatype.XSDdecimal), lit("7", XSDDatatype.XSDint),
    lit(" 7", XSDDatatype.XSDinteger), lit("-2", XSDDatatype.XSDinteger), NodeFactory.createLiteralString("7"), NodeFactory.createLiteralLang("7", "en"),
    NodeFactory.createLiteralString("sales"), NodeFactory.createLiteralLang("sales", "en"), lit("sales", XSDDatatype.XSDtoken),
    NodeFactory.createLiteralString("Sales"), NodeFactory.createLiteralLang("chat", "fr"), NodeFactory.createLiteralLang("chat", "en"),
    NodeFactory.createLiteralString("true"), lit("1", XSDDatatype.XSDboolean), lit("true", XSDDatatype.XSDboolean),
    NodeFactory.createLiteralString("null"), lit("2026-12-18", XSDDatatype.XSDdate),
    iri("s0"), iri("s1"), iri("s2"), iri("a"), NodeFactory.createBlankNode("n1"),
)

private val graphs: Arb<List<Triple>> = Arb.list(
    arbitrary { Triple.create(iri("s" + Arb.int(0..3).bind()), Arb.of(iri("p"), iri("q"), iri("r")).bind(), Arb.of(objects).bind()) },
    0..25,
)

/** In-memory facts of m/1: terms that the graph gives under one mapping or the other. */
private val memory: List<Term> = listOf(
    Term.iri(EX + "s1"), Term.iri(EX + "a"), Term.Num(7), Term.Str("7"), Term.Sym("sales"), Term.Sym("null"), Term.TRUE,
    Term.Fn(LANG_STRING, listOf(Term.Str("chat"), Term.Str("fr"))), Term.Fn(TYPED_LITERAL, listOf(Term.Str("7.0"), Term.iri(XSD + "decimal"))),
)

private val constants = listOf(
    "iri(\"${EX}s1\")", "iri(\"${EX}a\")", "iri(\"${EX}q\")", "7", "-2", "sales", "\"Sales\"", "\"7\"", "true", "null",
    "lang(\"chat\", \"fr\")", "typed(\"7.0\", iri(\"${XSD}decimal\"))", "bnode(\"n1\")",
)

private val relations = listOf("p" to 2, "q" to 2, "r" to 2, "t" to 3, "m" to 1)
private val variables = listOf("S", "O", "X", "Y")

private val atoms: Arb<String> = arbitrary {
    val (name, arity) = Arb.of(relations).bind()
    val args = List(arity) {
        when (Arb.int(0..9).bind()) {
            in 0..6 -> Arb.of(variables).bind()
            7, 8 -> Arb.of(constants).bind()
            else -> "_"
        }
    }
    "$name(${args.joinToString(", ")})"
}

private fun varsOf(literal: String): Set<String> = Regex("\\b[A-Z]\\b").findAll(literal).map { it.value }.toSet()

/** Joins between the relations, and with m, on objects and subjects: values that are equal terms in different RDF forms. */
private val joins: Arb<String> = arbitrary {
    val (r1, r2) = Arb.of("p", "q", "r").bind() to Arb.of("p", "q", "r").bind()
    val o = Arb.of(listOf("O") + constants).bind()
    when (Arb.int(0..5).bind()) {
        0 -> "h(S) :- $r1(S, O), m(O)."
        1 -> "h(S) :- $r1(S, O), $r2(T, O), S != T."
        2 -> "h(S) :- $r1(S, O), $r2(O, T)."
        3 -> "h(S, O) :- t(S, P, O), $r1(S, O)."
        4 -> "h(O) :- $r1(S, O), t(S, ${Arb.of(listOf("P") + constants).bind()}, $o)."
        else -> "c(O) :- m(O), t(_, _, O), $r2(_, O)."
    }
}

private val statements: Arb<String> = arbitrary { if (Arb.int(0..1).bind() == 0) joins.bind() else randomStatements.bind() }

private val randomStatements: Arb<String> = arbitrary {
    val positives = Arb.list(atoms, 1..3).bind()
    val bound = positives.flatMap(::varsOf).distinct()
    val extras = if (bound.isNotEmpty() && Arb.int(0..3).bind() == 0) {
        val v = Arb.of(bound).bind()
        listOf(Arb.of("not m($v)", "$v != ${Arb.of(constants).bind()}", "#count{ Q : q($v, Q) } = 0").bind())
    } else {
        emptyList()
    }
    val body = (positives + extras).joinToString(", ")
    val head = bound.take(Arb.int(0..2).bind())
    when (Arb.int(0..9).bind()) {
        0 -> ":- $body."
        1 -> "m(${Arb.of(constants).bind()}) :- $body."
        2 -> Arb.list(atoms, 1..2).bind().let { condition ->
            val v = condition.flatMap(::varsOf).firstOrNull() ?: "1"
            "{ c($v) : ${condition.joinToString(", ")} } 1."
        }
        else -> "h${if (head.isEmpty()) "" else head.joinToString(", ", "(", ")")} :- $body."
    }
}

private val programs: Arb<String> = arbitrary {
    val show = Arb.of(
        "#show h/0. #show h/1. #show h/2. #show c/1.", "#show h/0. #show h/1. #show h/2. #show c/1.",
        "#show h/0. #show h/1. #show h/2. #show c/1.", "#show h/1. #show p/2.", "",
    ).bind()
    show + "\n" + Arb.list(statements, 1..4).bind().joinToString("\n")
}

/** A store that records the queries it runs. */
private fun recording(dataset: Dataset, queries: MutableList<String>): RdfStore = RdfStore {
    val connection = RDFConnection.connect(dataset)
    proxy(RDFConnection::class.java, connection) { method, args ->
        if (method == "query" && args?.firstOrNull() is Query) queries += args.first().toString()
    }
}

private fun <T : Any> proxy(iface: Class<T>, target: T, observe: (String, Array<Any?>?) -> Unit): T = iface.cast(
    Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { self, method, args ->
        observe(method.name, args)
        val result = try {
            method.invoke(target, *args.orEmpty())
        } catch (e: InvocationTargetException) {
            throw e.targetException
        }
        @Suppress("UNCHECKED_CAST")
        when {
            method.returnType == QueryExecutionBuilder::class.java -> {
                val builder = result as QueryExecutionBuilder
                // A builder returns itself for chaining: keep returning the proxy.
                proxy(QueryExecutionBuilder::class.java, builder, observe).let { p -> if (result === target) self else p }
            }
            result === target -> self
            else -> result
        }
    },
)

private fun dataset(triples: List<Triple>): Dataset = DatasetFactory.create().apply { triples.forEach { defaultModel.graph.add(it) } }

private fun AspModule.sources(store: RdfStore, literals: LiteralMapping) {
    fromSparql(store, "SELECT ?s ?o WHERE { ?s <${EX}p> ?o }", "p", literals = literals)
    fromSparql(store, "SELECT ?s ?o WHERE { ?s <${EX}q> ?o } ORDER BY ?s ?o LIMIT 50", "q", literals = literals)
    fromSparql(store, "SELECT ?s ?o WHERE { ?s <${EX}r> ?x OPTIONAL { ?x <${EX}p> ?o } }", "r", literals = literals)
    fromGraph(store, "t", literals = literals)
}

private fun answers(module: AspModule, pushDown: Boolean): List<String> {
    module.pushDown = pushDown
    return kasp { module.solve().map { a -> "$a ${a.cost}" }.toList() }
}

/** The SPARQL join push-down: random graphs and programs, the same answer sets in the same order with and without it. */
internal class RdfJoinPushDownSpec : FunSpec({

    test("the answer sets and their order are the same with and without push-down, under both literal mappings") {
        var joined = 0
        checkAll(CASES, PropTestConfig(seed = 22), graphs, programs, Arb.of(LiteralMapping.entries), Arb.list(Arb.of(memory), 0..4)) { triples, program, literals, m ->
            val queries = ArrayList<String>()
            val store = recording(dataset(triples), queries)
            val module = aspModule {
                sources(store, literals)
                facts(*m.map { Atom("m", listOf(it)) }.toTypedArray())
                +program
            }
            val plain = answers(module, pushDown = false)
            queries.clear()
            val pushed = answers(module, pushDown = true)
            if (queries.any { " IN (" in it || "sameTerm" in it && "||" in it }) joined++
            withClue("triples $triples\nliterals $literals\nm $m\nprogram:\n$program\nqueries:\n${queries.joinToString("\n")}") {
                pushed shouldBe plain
            }
        }
        println("RdfJoinPushDownSpec: $CASES cases, $joined with a semi-join pushed into SPARQL")
        withClue("programs with a semi-join pushed into SPARQL") { joined shouldBeGreaterThan CASES / 10 }
    }

    test("a join of two queries on one store reads only the solutions with a partner") {
        val triples = (0 until 500).map { i -> Triple.create(iri("s$i"), iri("p"), lit("${i % 50}", XSDDatatype.XSDinteger)) } +
            (0 until 50).map { i -> Triple.create(iri("d$i"), iri("q"), lit("$i", XSDDatatype.XSDinteger)) } +
            listOf(Triple.create(iri("d3"), iri("r"), NodeFactory.createLiteralString("sales")))
        val queries = ArrayList<String>()
        val store = recording(dataset(triples), queries)
        val module = aspModule {
            pushDown = true
            fromSparql(store, "SELECT ?s ?n WHERE { ?s <${EX}p> ?n }", "member")
            fromSparql(store, "SELECT ?d ?n WHERE { ?d <${EX}q> ?n }", "dept")
            fromSparql(store, "SELECT ?d ?name WHERE { ?d <${EX}r> ?name }", "named")
            +"#show r/1. r(S) :- member(S, N), dept(D, N), named(D, sales)."
        }
        val expected = (0 until 500).filter { it % 50 == 3 }.map { "r(iri(\"${EX}s$it\"))" }.sorted().joinToString(" ")
        answers(module, pushDown = true).single() shouldBe "$expected []"
        // named is read first (a constant), dept gets its subjects, member the numbers of dept.
        queries shouldHaveSize 3
        queries[0] shouldContain "str(?name) = \"sales\""
        queries[1] shouldContain "sameTerm(?d, <${EX}d3>)"
        queries[2] shouldContain "?n IN (3)"
        answers(module, pushDown = false).single() shouldBe "$expected []"
    }
})
