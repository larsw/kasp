package io.kasp.ground

import io.kasp.syntax.Aggregate
import io.kasp.syntax.AggregateElement
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.ChoiceElement
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Guard
import io.kasp.syntax.Head
import io.kasp.syntax.Literal
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.hasInterval
import io.kasp.syntax.mapTerms

/**
 * Intervals as gringo reads them (issue #30): a term with an interval is a fresh variable `#R1` and
 * an equality `#R1 = 1..2` beside it, which binds the variable to each value in turn. So a rule, or an
 * element of a choice or aggregate, stands for one per value, as it does for the alternatives of a
 * pool: `a :- q(1..2).` is a disjunction of bodies, and so is `a :- not q(1..2).`. The equality is
 *  - in the condition of the element, for an interval in an element of a choice or aggregate (its
 *    atom, terms or condition): `{p : q(1..2)}` is `{p : q(#R1), #R1 = 1..2}`;
 *  - in the body for all others, also those in bounds, weights and the heads of disjunctions:
 *    `p(1..2) | q.` is `p(#R1) | q :- #R1 = 1..2.`, two rules, not one with three head atoms.
 *
 * Intervals that the grounder expands to the same effect itself stay: those of a single head atom,
 * those of the atoms of a choice without bounds (with bounds, [CoreRewriter] counts the atoms, and the
 * one counted must be the one chosen), and those in `X = t`.
 */
internal object Intervals {

    /** Starts the names of the fresh variables; ASP text cannot produce it. */
    private const val PREFIX = "#R"

    fun isFresh(variable: String): Boolean = variable.startsWith(PREFIX)

    fun rewrite(statement: Statement): Statement {
        if (statement is Rule && statement.isFact) return statement
        var variables = 0
        return Rewriting { Term.Var("$PREFIX${++variables}") }.rewrite(statement)
    }

    /** [statement] as it was before [rewrite], for messages. */
    fun written(rewritten: Statement): Statement {
        val statement = CoreRewriter.withoutBoundTests(rewritten)
        if (statement is Rule && statement.isFact) return statement
        val values = values(statement)
        if (values.isEmpty()) return statement
        fun List<Literal>.written(): List<Literal> = filterNot(::isRange).map { l ->
            if (l !is AggregateLiteral) l
            else l.copy(aggregate = l.aggregate.copy(elements = l.aggregate.elements.map { it.copy(condition = it.condition.written()) }))
        }
        return when (statement) {
            is Rule -> Rule(
                when (val h = statement.head) {
                    is Choice -> h.copy(elements = h.elements.map { it.copy(condition = it.condition.written()) })
                    else -> h
                },
                statement.body.written(),
            )
            is WeakConstraint -> statement.copy(body = statement.body.written())
            is ShowDirective -> statement
        }.mapTerms { t -> values[(t as? Term.Var)?.name] ?: t }
    }

    /** [atom] of [statement] as it was before [rewrite], for messages. */
    fun written(atom: Atom, statement: Statement): Atom {
        val values = values(statement)
        return atom.mapTerms { t -> values[(t as? Term.Var)?.name] ?: t }
    }

    /** Whether [l] is an equality that [rewrite] added. */
    private fun isRange(l: Literal): Boolean = l is Comparison && l.left is Term.Var && isFresh(l.left.name) && l.right.hasInterval()

    /** The term that each fresh variable of [statement] stands for. */
    private fun values(statement: Statement): Map<String, Term> = buildMap {
        fun collect(ls: List<Literal>) {
            for (l in ls) when (l) {
                is Comparison -> if (isRange(l)) put((l.left as Term.Var).name, l.right)
                is AggregateLiteral -> l.aggregate.elements.forEach { collect(it.condition) }
                is AtomLiteral -> Unit
            }
        }
        when (statement) {
            is Rule -> {
                (statement.head as? Choice)?.elements?.forEach { collect(it.condition) }
                collect(statement.body)
            }
            is WeakConstraint -> collect(statement.body)
            is ShowDirective -> Unit
        }
    }

    private class Rewriting(private val fresh: () -> Term.Var) {

        /** The equalities added to the conjunction being rewritten. */
        private var ranges = ArrayList<Literal>()

        fun rewrite(st: Statement): Statement = when (st) {
            is Rule -> conjunction({ st.body.map(::literal) to st.head?.let(::head) }) { body, head -> Rule(head, body) }
            is WeakConstraint -> conjunction({ st.body.map(::literal) to Triple(term(st.weight), term(st.level), st.terms.map(::term)) }) { body, (w, l, ts) ->
                WeakConstraint(body, w, l, ts)
            }
            is ShowDirective -> st
        }

        /**
         * The conjunction that [parts] gives, with the equalities for the intervals rewritten meanwhile
         * before it: so that a variable bound by one is bound before an aggregate or atom is looked at.
         */
        private inline fun <A, B> conjunction(parts: () -> Pair<List<Literal>, A>, build: (List<Literal>, A) -> B): B {
            val outer = ranges
            val own = ArrayList<Literal>()
            ranges = own
            val (literals, rest) = parts()
            ranges = outer
            return build(if (own.isEmpty()) literals else own + literals, rest)
        }

        /** A variable for [t], if it has an interval. */
        private fun term(t: Term): Term = if (t.hasInterval()) range(t) else t

        private fun range(t: Term): Term.Var = fresh().also { ranges += Comparison(it, CmpOp.EQ, t) }

        /** An argument of an atom: function terms stay, as their other arguments may bind variables. */
        private fun argument(t: Term): Term = when {
            !t.hasInterval() -> t
            t is Term.Fn -> t.copy(args = t.args.map(::argument))
            else -> range(t)
        }

        private fun atom(a: Atom): Atom = if (a.args.any { it.hasInterval() }) a.copy(args = a.args.map(::argument)) else a

        private fun guard(g: Guard?): Guard? = g?.copy(term = term(g.term))

        private fun literal(l: Literal): Literal = when (l) {
            is AtomLiteral -> l.copy(atom = atom(l.atom))
            is Comparison -> if (l.op == CmpOp.EQ && (l.left is Term.Var || l.right is Term.Var)) l else Comparison(term(l.left), l.op, term(l.right))
            is AggregateLiteral -> l.copy(aggregate = aggregate(l.aggregate))
        }

        private fun aggregate(a: Aggregate): Aggregate = a.copy(
            elements = a.elements.map { e ->
                conjunction({ e.condition.map(::literal) to e.terms.map(::term) }) { condition, terms -> AggregateElement(terms, condition) }
            },
            lower = guard(a.lower),
            upper = guard(a.upper),
        )

        private fun head(h: Head): Head = when (h) {
            is Disjunction -> if (h.atoms.size < 2) h else Disjunction(h.atoms.map(::atom))
            is Choice -> {
                val counted = h.lower != null || h.upper != null
                Choice(
                    h.elements.map { e ->
                        conjunction({ e.condition.map(::literal) to if (counted) atom(e.atom) else e.atom }) { condition, atom -> ChoiceElement(atom, condition) }
                    },
                    guard(h.lower),
                    guard(h.upper),
                )
            }
        }
    }
}
