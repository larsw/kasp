package io.kasp.rdf

import arrow.core.Either
import arrow.core.None
import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.context.ensure
import arrow.core.raise.context.raise
import io.kasp.AnswerSet
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.mapping.NULL_TERM
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import org.apache.jena.atlas.AtlasException
import org.apache.jena.atlas.web.HttpException
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.graph.Triple
import org.apache.jena.query.Dataset
import org.apache.jena.query.Query
import org.apache.jena.query.QueryFactory
import org.apache.jena.query.QuerySolutionMap
import org.apache.jena.query.Syntax
import org.apache.jena.rdf.model.ModelFactory
import org.apache.jena.rdf.model.RDFNode
import org.apache.jena.rdfconnection.RDFConnection
import org.apache.jena.rdfconnection.RDFConnectionRemote
import org.apache.jena.shared.JenaException
import org.apache.jena.sparql.modify.request.QuadDataAcc
import org.apache.jena.sparql.modify.request.UpdateDataInsert
import org.apache.jena.update.UpdateRequest
import java.math.BigDecimal
import java.math.BigInteger
import java.net.URI
import java.time.Instant
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.OffsetDateTime

/*
 * RDF data via SPARQL, in the style of kasp's JDBC access (fromTable, fromQuery, toTable).
 *
 * RDF terms become ASP terms as follows:
 *  - an IRI becomes iri("http://..."), a blank node bnode("label"), an RDF 1.2 triple term
 *    triple(S,P,O);
 *  - literals follow the JDBC conventions: xsd:integer and its subtypes become numbers, as do
 *    xsd:decimal values that are whole; xsd:boolean becomes true or false; strings (with or
 *    without a language tag, which is dropped) become a symbol when they are a valid symbolic
 *    constant and a quoted string otherwise, as in the object mapping; every other literal
 *    becomes its lexical form as a string;
 *  - a variable that a solution leaves unbound (OPTIONAL) becomes null.
 *
 * Writing back reverses this: iri, bnode, and triple terms become IRIs, blank nodes, and triple
 * terms; numbers become xsd:integer, true and false xsd:boolean, and every other term a string
 * literal.
 */

/** Function term for a blank node: `bnode("label")`. Labels are only meaningful within one read. */
public const val BNODE: String = "bnode"

/** Function term for an RDF 1.2 triple term: `triple(S,P,O)`. */
public const val TRIPLE_TERM: String = "triple"

private val INTEGER_TYPES: Set<String> = listOf(
    XSDDatatype.XSDinteger, XSDDatatype.XSDint, XSDDatatype.XSDlong, XSDDatatype.XSDshort, XSDDatatype.XSDbyte,
    XSDDatatype.XSDnonNegativeInteger, XSDDatatype.XSDpositiveInteger,
    XSDDatatype.XSDnonPositiveInteger, XSDDatatype.XSDnegativeInteger,
    XSDDatatype.XSDunsignedLong, XSDDatatype.XSDunsignedInt, XSDDatatype.XSDunsignedShort, XSDDatatype.XSDunsignedByte,
).map { it.uri }.toSet()

private val TRUE_NODE: Node = NodeFactory.createLiteralDT("true", XSDDatatype.XSDboolean)
private val FALSE_NODE: Node = NodeFactory.createLiteralDT("false", XSDDatatype.XSDboolean)

private const val GRAPH_QUERY = "SELECT ?s ?p ?o WHERE { ?s ?p ?o }"
private const val NAMED_GRAPH_QUERY = "SELECT ?s ?p ?o WHERE { GRAPH ?graph { ?s ?p ?o } }"

/**
 * Where kasp sends SPARQL queries and updates. kasp opens a connection for each query or update
 * and closes it afterwards, as it does with a JDBC `DataSource`.
 */
public fun interface RdfStore {
    public fun connect(): RDFConnection
}

/** A store over a local Jena [dataset] (use `DatasetFactory.wrap(model)` for a single model). */
public fun RdfStore(dataset: Dataset): RdfStore = RdfStore { RDFConnection.connect(dataset) }

/**
 * A store over a remote SPARQL endpoint, such as a Fuseki dataset `http://localhost:3030/ds`.
 * [updateEndpoint] is only needed when the server takes updates at a different URL.
 */
public fun RdfStore(endpoint: String, updateEndpoint: String = endpoint): RdfStore = RdfStore {
    RDFConnectionRemote.newBuilder().queryEndpoint(endpoint).updateEndpoint(updateEndpoint).build()
}

/**
 * Maps the solutions of a SPARQL `SELECT` [query] to facts of [predicate], one argument per
 * projected variable, each time the module is solved. The variable names become the
 * predicate's columns for named notation. [parameters] are substituted for variables of the
 * query before it runs, like the `?` parameters of an SQL query: values may be `java.net.URI`
 * (an IRI), strings, numbers, booleans, dates and times, ASP terms, or Jena nodes.
 *
 * Push-down is opt-in: when [AspModule.pushDown] is on (off by default), the constants that the
 * rules require of the relation's arguments become a `FILTER` on the projected variables, so
 * only the solutions the rules can use are read; see [AspModule.selectiveSource] for when that
 * is the case. If the narrowed query fails, the query is run as given. [pushDown] = `false`
 * opts this source out. The answer sets are the same, but a relation that is not shown is read
 * back as only the solutions that were read, and the answer-set order can differ; use
 * `output()` for relations read back.
 */
public fun AspModule.fromSparql(
    store: RdfStore,
    query: String,
    predicate: String,
    parameters: Map<String, Any> = emptyMap(),
    pushDown: Boolean = true,
): AspModule = selectiveSource(
    predicate,
    { parseSelect(query).resultVars },
    { selection ->
        val parsed = parseSelect(query)
        val narrowed = if (pushDown) narrowed(parsed, selection(parsed.resultVars.size)) else None
        narrowed.fold(
            { select(store, parsed, predicate, parameters) },
            { q ->
                selectNarrowed(store, q, predicate, parameters).getOrElse { rejection ->
                    LOG.log(
                        System.Logger.Level.WARNING,
                        "push-down: the SPARQL query for '$predicate' failed in its narrowed form " +
                            "(${rejection.message}); reading the whole relation instead. Query: ${q.serialize().trim()}",
                    )
                    select(store, parsed, predicate, parameters)
                }
            },
        )
    },
)

/** The signature of 0.3.0, kept for binary compatibility; use the overload with `pushDown`. */
@Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
public fun AspModule.fromSparql(
    store: RdfStore,
    query: String,
    predicate: String,
    parameters: Map<String, Any> = emptyMap(),
): AspModule = fromSparql(store, query, predicate, parameters, true)

/**
 * Maps every triple of the default graph, or of the named [graph], to a fact
 * `predicate(S, P, O)` with the columns `s`, `p`, and `o`. When [AspModule.pushDown] is on,
 * constants that the rules require (`triple(S, iri("..."), O)`) narrow the triple pattern, as
 * for [fromSparql]; [pushDown] = `false` opts this source out.
 */
public fun AspModule.fromGraph(
    store: RdfStore,
    predicate: String = "triple",
    graph: String? = null,
    pushDown: Boolean = true,
): AspModule =
    if (graph == null) {
        fromSparql(store, GRAPH_QUERY, predicate, pushDown = pushDown)
    } else {
        fromSparql(store, NAMED_GRAPH_QUERY, predicate, mapOf("graph" to URI(graph)), pushDown)
    }

/** The signature of 0.3.0, kept for binary compatibility; use the overload with `pushDown`. */
@Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
public fun AspModule.fromGraph(store: RdfStore, predicate: String = "triple", graph: String? = null): AspModule =
    fromGraph(store, predicate, graph, true)

/**
 * Writes the atoms of [predicate] in this answer set as triples of the default graph or of the
 * named [graph], in a single SPARQL update: all triples are written or none.
 *
 * Without a [property], the atoms must have arity 3 and are read as (subject, property,
 * object). With a [property] IRI, an atom `p(S, O)` becomes the triple `S property O`, and an
 * atom `p(S)` the triple `S property true`. Returns the number of triples written.
 */
context(_: Raise<KaspError>)
public fun AnswerSet.toGraph(store: RdfStore, predicate: String, property: String? = null, graph: String? = null): Int {
    val atoms = atoms(predicate)
    if (atoms.isEmpty()) return 0
    val arity = atoms.first().args.size
    ensure(atoms.all { it.args.size == arity }) {
        KaspError.DatabaseError("predicate '$predicate' is used with several arities")
    }
    val propertyNode = property?.let(NodeFactory::createURI)
    if (propertyNode == null) {
        ensure(arity == 3) { KaspError.ArityMismatch(predicate, 3, arity, "toGraph($predicate) without a property") }
    } else {
        ensure(arity == 1 || arity == 2) { KaspError.ArityMismatch(predicate, 2, arity, "toGraph($predicate, property = <$property>)") }
    }
    val triples = atoms.map { tripleOf(it.args, propertyNode) }
    val quads = QuadDataAcc().apply {
        graph?.let { setGraph(NodeFactory.createURI(it)) }
        triples.forEach(::addTriple)
    }
    jena { store.connect().use { it.update(UpdateRequest().add(UpdateDataInsert(quads))) } }
    return triples.size
}

/** The ASP term for an RDF node; `null` (an unbound variable) becomes the symbol `null`. */
public fun Node?.toTerm(): Term = when {
    this == null -> NULL_TERM
    isURI -> Term.iri(uri)
    isBlank -> Term.Fn(BNODE, listOf(Term.Str(blankNodeLabel)))
    isTripleTerm -> triple.let { Term.Fn(TRIPLE_TERM, listOf(it.subject.toTerm(), it.predicate.toTerm(), it.`object`.toTerm())) }
    isLiteral -> literalTerm(this)
    else -> Term.Str(toString())
}

/** The RDF node for a ground ASP term; `null` has no RDF form and raises a [KaspError.ConversionError]. */
context(_: Raise<KaspError>)
public fun Term.toNode(): Node = when (this) {
    NULL_TERM -> raise(KaspError.ConversionError("null", "an RDF term", "null stands for an unbound value"))
    Term.TRUE -> TRUE_NODE
    Term.FALSE -> FALSE_NODE
    is Term.Num -> NodeFactory.createLiteralDT(value.toString(), XSDDatatype.XSDinteger)
    is Term.Str -> NodeFactory.createLiteralString(value)
    is Term.Sym -> NodeFactory.createLiteralString(name)
    is Term.Fn -> functionNode(this)
    Term.Inf, Term.Sup -> NodeFactory.createLiteralString(this.toString())
    else -> raise(KaspError.ConversionError(this.toString(), "an RDF term", "the term is not ground"))
}

// ----------------------------------------------------------------------------------------------

context(_: Raise<KaspError>)
private fun functionNode(fn: Term.Fn): Node = Term.iriOf(fn).map(NodeFactory::createURI).getOrElse {
    val label = (fn.args.singleOrNull() as? Term.Str)?.value
    when {
        fn.name == BNODE && label != null -> NodeFactory.createBlankNode(label)
        fn.name == TRIPLE_TERM && fn.args.size == 3 -> fn.args.let { (s, p, o) ->
            NodeFactory.createTripleTerm(resource(s, "subject"), iriNode(p, "property"), o.toNode())
        }
        else -> NodeFactory.createLiteralString(fn.toString())
    }
}

context(_: Raise<KaspError>)
private fun tripleOf(args: List<Term>, property: Node?): Triple {
    val subject = resource(args[0], "subject")
    return when {
        property == null -> Triple.create(subject, iriNode(args[1], "property"), args[2].toNode())
        args.size == 2 -> Triple.create(subject, property, args[1].toNode())
        else -> Triple.create(subject, property, TRUE_NODE)
    }
}

context(_: Raise<KaspError>)
private fun resource(term: Term, role: String): Node = term.toNode().also {
    ensure(it.isURI || it.isBlank) {
        KaspError.ConversionError(term.toString(), "an RDF $role", "a $role must be iri(\"...\") or bnode(\"...\")")
    }
}

context(_: Raise<KaspError>)
private fun iriNode(term: Term, role: String): Node =
    Term.iriOf(term).map(NodeFactory::createURI)
        .getOrElse { raise(KaspError.ConversionError(term.toString(), "an RDF $role", "a $role must be iri(\"...\")")) }

private fun literalTerm(node: Node): Term {
    val lexical = node.literalLexicalForm
    return when {
        node.literalLanguage.isNotEmpty() -> Term.fromText(lexical)
        node.literalDatatypeURI in INTEGER_TYPES ->
            lexical.trim().toBigIntegerOrNull()?.let(::exactLong)?.let(Term::Num) ?: Term.Str(lexical)
        node.literalDatatypeURI == XSDDatatype.XSDdecimal.uri ->
            lexical.trim().toBigDecimalOrNull()?.let(::exactLong)?.let(Term::Num) ?: Term.Str(lexical)
        node.literalDatatypeURI == XSDDatatype.XSDboolean.uri -> when (lexical.trim()) {
            "true", "1" -> Term.TRUE
            "false", "0" -> Term.FALSE
            else -> Term.Str(lexical)
        }
        node.literalDatatypeURI == XSDDatatype.XSDstring.uri -> Term.fromText(lexical)
        else -> Term.Str(lexical)
    }
}

private fun exactLong(value: BigInteger): Long? = runCatching { value.longValueExact() }.getOrNull()

private fun exactLong(value: BigDecimal): Long? = runCatching { value.longValueExact() }.getOrNull()

context(_: Raise<KaspError>)
private fun parseSelect(text: String): Query {
    val query = jena { QueryFactory.create(text, Syntax.syntaxARQ) }
    ensure(query.isSelectType) { KaspError.DatabaseError("fromSparql needs a SELECT query, not ${query.queryType()}") }
    return query
}

private val LOG = System.getLogger("io.kasp")

context(_: Raise<KaspError>)
private fun substitution(parameters: Map<String, Any>): QuerySolutionMap = QuerySolutionMap().apply {
    val model = ModelFactory.createDefaultModel()
    parameters.forEach { [name, value] -> add(name, model.asRDFNode(parameterNode(name, value))) }
}

private fun execute(connection: RDFConnection, query: Query, substitution: QuerySolutionMap, predicate: String): List<Atom> {
    val variables = query.resultVars
    return connection.newQuery().query(query).substitution(substitution).build().use { execution ->
        execution.execSelect().asSequence()
            .map { row -> Atom(predicate, variables.map { row.get(it)?.asNode().toTerm() }) }
            .toList()
    }
}

context(_: Raise<KaspError>)
private fun select(store: RdfStore, query: Query, predicate: String, parameters: Map<String, Any>): List<Atom> {
    val substitution = substitution(parameters)
    return jena { store.connect().use { execute(it, query, substitution, predicate) } }
}

/**
 * Runs the narrowed [query]; an error of the query itself is returned, not raised. A bad
 * parameter or a failure to connect is raised as it is.
 */
context(_: Raise<KaspError>)
private fun selectNarrowed(store: RdfStore, query: Query, predicate: String, parameters: Map<String, Any>): Either<RuntimeException, List<Atom>> {
    val substitution = substitution(parameters)
    return jena {
        store.connect().use { connection ->
            try {
                Either.Right(execute(connection, query, substitution, predicate))
            } catch (e: JenaException) {
                Either.Left(e)
            } catch (e: HttpException) {
                Either.Left(e)
            } catch (e: AtlasException) {
                Either.Left(e)
            }
        }
    }
}

context(_: Raise<KaspError>)
private fun parameterNode(name: String, value: Any): Node = when (value) {
    is Node -> value
    is RDFNode -> value.asNode()
    is Term -> value.toNode()
    is URI -> NodeFactory.createURI(value.toString())
    is String -> NodeFactory.createLiteralString(value)
    is Boolean -> if (value) TRUE_NODE else FALSE_NODE
    is Int, is Long, is Short, is Byte, is BigInteger -> NodeFactory.createLiteralDT(value.toString(), XSDDatatype.XSDinteger)
    is BigDecimal -> NodeFactory.createLiteralDT(value.toPlainString(), XSDDatatype.XSDdecimal)
    is Double, is Float -> NodeFactory.createLiteralDT(value.toString(), XSDDatatype.XSDdouble)
    is LocalDate -> NodeFactory.createLiteralDT(value.toString(), XSDDatatype.XSDdate)
    is LocalDateTime, is OffsetDateTime, is Instant -> NodeFactory.createLiteralDT(value.toString(), XSDDatatype.XSDdateTime)
    else -> raise(
        KaspError.ConversionError(value.toString(), "an RDF term", "parameter ?$name has the unsupported type ${value::class.qualifiedName}"),
    )
}

/** Runs [block] and reports Jena's exceptions (parse errors, HTTP and I/O failures) as [KaspError.DatabaseError]. */
context(_: Raise<KaspError>)
private inline fun <T> jena(block: () -> T): T = try {
    block()
} catch (e: JenaException) {
    raise(KaspError.DatabaseError(e.message ?: e.toString(), e))
} catch (e: HttpException) {
    raise(KaspError.DatabaseError(e.message ?: e.toString(), e))
} catch (e: AtlasException) {
    raise(KaspError.DatabaseError(e.message ?: e.toString(), e))
}
