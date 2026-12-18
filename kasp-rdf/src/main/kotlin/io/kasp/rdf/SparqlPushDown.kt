package io.kasp.rdf

import arrow.core.Option
import arrow.core.Some
import arrow.core.none
import arrow.core.raise.either
import io.kasp.module.ArgumentCondition
import io.kasp.module.Selection
import io.kasp.module.pushable
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import org.apache.jena.datatypes.xsd.XSDDatatype
import org.apache.jena.graph.Node
import org.apache.jena.graph.NodeFactory
import org.apache.jena.query.Query
import org.apache.jena.sparql.core.Var
import org.apache.jena.sparql.expr.E_Datatype
import org.apache.jena.sparql.expr.E_Equals
import org.apache.jena.sparql.expr.E_IsNumeric
import org.apache.jena.sparql.expr.E_LogicalAnd
import org.apache.jena.sparql.expr.E_LogicalNot
import org.apache.jena.sparql.expr.E_LogicalOr
import org.apache.jena.sparql.expr.E_OneOf
import org.apache.jena.sparql.expr.E_SameTerm
import org.apache.jena.sparql.expr.E_Str
import org.apache.jena.sparql.expr.Expr
import org.apache.jena.sparql.expr.ExprList
import org.apache.jena.sparql.expr.ExprVar
import org.apache.jena.sparql.expr.NodeValue
import org.apache.jena.sparql.syntax.ElementFilter
import org.apache.jena.sparql.syntax.ElementGroup
import org.apache.jena.sparql.syntax.ElementSubQuery

/*
 * SPARQL for a selection (see io.kasp.module.Selection): a FILTER over the projected variables,
 * added to the query's top-level group when that is equivalent to filtering its solutions (no
 * grouping, aggregates, projection expressions, LIMIT, OFFSET or trailing VALUES), and
 * otherwise around the query as a subquery: SELECT vars WHERE { { query } FILTER(...) }.
 * Values are expression constants (NodeValue), never spliced into query text.
 *
 * Only equalities are pushed, each as a filter that keeps every node that toTerm maps to the
 * constant (and possibly more):
 *  - iri("i"): sameTerm(?v, <i>); only that IRI gives the term;
 *  - lang(...) and typed(...): sameTerm(?v, literal) with the literal the term stands for;
 *    only LiteralMapping.Exact gives these terms, and only from that literal;
 *  - a string or symbol s: str(?v) = "s"; every literal that gives s, whatever its datatype or
 *    language, has the lexical form s. `true`, `false` and `null` are not pushed (booleans with
 *    the lexical form 1 or 0, and unbound variables, give them too);
 *  - an integer n: ?v = n || str(?v) = "n" || (datatype(?v) IN (integer and decimal types) &&
 *    !isNumeric(?v)); the first catches numeric literals with any lexical form, the second
 *    strings, and the third ill-formed numeric literals that kasp still reads as n.
 * Ordering comparisons are not pushed: ASP orders every non-number after every number, and the
 * nodes that become numbers are not a SPARQL type.
 */

private val NUMERIC_DATATYPES: List<XSDDatatype> = listOf(
    XSDDatatype.XSDinteger, XSDDatatype.XSDint, XSDDatatype.XSDlong, XSDDatatype.XSDshort, XSDDatatype.XSDbyte,
    XSDDatatype.XSDnonNegativeInteger, XSDDatatype.XSDpositiveInteger,
    XSDDatatype.XSDnonPositiveInteger, XSDDatatype.XSDnegativeInteger,
    XSDDatatype.XSDunsignedLong, XSDDatatype.XSDunsignedInt, XSDDatatype.XSDunsignedShort, XSDDatatype.XSDunsignedByte,
    XSDDatatype.XSDdecimal,
)

/** Symbols that nodes other than literals with that lexical form also give. */
private val UNPUSHED_SYMBOLS = setOf("true", "false", "null")

/**
 * [query] narrowed to the solutions of [selection], or [arrow.core.None] when nothing can be
 * pushed. Positions refer to the query's projected variables.
 */
internal fun narrowed(query: Query, selection: Selection): Option<Query> {
    val variables = query.resultVars
    return selection
        .pushable { c -> Option.fromNullable(variables.getOrNull(c.position)).flatMap { filterFor(Var.alloc(it), c) } }
        .map { alternatives ->
            val filter = alternatives
                .map { conjunction -> conjunction.reduce<Expr, Expr> { a, b -> E_LogicalAnd(a, b) } }
                .reduceOrNull<Expr, Expr> { a, b -> E_LogicalOr(a, b) } ?: NodeValue.FALSE
            if (filtersInPlace(query)) inPlace(query, filter) else wrapped(query, variables, filter)
        }
}

private fun filtersInPlace(query: Query): Boolean =
    query.queryPattern is ElementGroup && !query.hasAggregators() && !query.hasGroupBy() && !query.hasHaving() &&
        !query.hasLimit() && !query.hasOffset() && !query.hasValues() && query.project.exprs.isEmpty()

private fun inPlace(query: Query, filter: Expr): Query = query.cloneQuery().apply {
    (queryPattern as ElementGroup).addElement(ElementFilter(filter))
}

private fun wrapped(query: Query, variables: List<String>, filter: Expr): Query = Query().apply {
    setQuerySelectType()
    prefixMapping = query.prefixMapping
    variables.forEach { addResultVar(it) }
    queryPattern = ElementGroup().apply {
        addElement(ElementSubQuery(query.cloneQuery()))
        addElement(ElementFilter(filter))
    }
}

private fun filterFor(variable: Var, condition: ArgumentCondition): Option<Expr> {
    if (condition.op != CmpOp.EQ) return none()
    val v = ExprVar(variable)
    return when (val value = condition.value) {
        is Term.Fn -> Term.iriOf(value)
            .fold({ literalOf(value) }, { Some(NodeFactory.createURI(it)) })
            .map { E_SameTerm(v, NodeValue.makeNode(it)) }
        is Term.Str -> Some(lexicalForm(v, value.value))
        is Term.Sym -> if (value.name in UNPUSHED_SYMBOLS) none() else Some(lexicalForm(v, value.name))
        is Term.Num -> Some(
            E_LogicalOr(
                E_LogicalOr(E_Equals(v, NodeValue.makeInteger(value.value)), lexicalForm(v, value.value.toString())),
                E_LogicalAnd(
                    E_OneOf(E_Datatype(v), ExprList(NUMERIC_DATATYPES.map { NodeValue.makeNode(NodeFactory.createURI(it.uri)) })),
                    E_LogicalNot(E_IsNumeric(v)),
                ),
            ),
        )
        else -> none()
    }
}

/** The literal that a `lang(...)` or `typed(...)` term stands for. */
private fun literalOf(term: Term.Fn): Option<Node> =
    if (term.name == LANG_STRING || term.name == TYPED_LITERAL) {
        either { term.toNode() }.getOrNone().filter { it.isLiteral }
    } else {
        none()
    }

private fun lexicalForm(v: ExprVar, text: String): Expr = E_Equals(E_Str(v), NodeValue.makeString(text))
