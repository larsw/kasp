package io.kasp.ground

import arrow.core.Option
import arrow.core.toOption
import io.kasp.syntax.AggFunction
import io.kasp.syntax.Aggregate
import io.kasp.syntax.AggregateElement
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Literal
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Signature
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.atoms
import io.kasp.syntax.containsArithmetic
import io.kasp.syntax.externalValue
import io.kasp.syntax.hasInterval
import io.kasp.syntax.variables
import java.util.IdentityHashMap

/** Prefix of auxiliary predicates introduced by rewriting; such atoms are never shown. */
internal const val AUX_PREFIX: String = "__"

/**
 * A program in the fragment the grounder handles. [ownBodies] has its choice rules whose body is an atom
 * of its own in gringo's output (see [CoreRewriter.hasOwnBody]), by identity, each with the constraint for
 * its bounds, if it had bounds. If it is [assignable], the values of its external atoms are not part of the
 * ground program (see [GroundProgram.externals]).
 */
internal class CoreProgram(val statements: List<Statement>, val ownBodies: Map<Statement, Option<Statement>>, val assignable: Boolean)

/**
 * Normalises a parsed program into the fragment the grounder handles directly:
 *  - intervals become variables bound by an equality beside them (see [Intervals]);
 *  - choice rules with cardinality bounds become unbounded choices plus `#count` constraints;
 *  - anonymous variables under default negation are projected into auxiliary predicates,
 *    so `not p(X,_)` means "there is no `p(X,Y)`";
 *  - classical negation `-p` gets the consistency constraint `:- p(X), -p(X).`
 */
internal object CoreRewriter {

    fun rewrite(program: Program, assignable: Boolean = false): CoreProgram {
        val out = ArrayList<Statement>()
        val projections = Projections()
        val externals = program.statements.filterIsInstance<Rule>()
            .filter { r -> r.externalValue().isSome { it == "true" || it == "free" || assignable && it == "false" } }
            .flatMapTo(HashSet()) { r -> (r.head as Disjunction).atoms.map { it.signature } }
        val ownBodies = IdentityHashMap<Statement, Option<Statement>>()
        for (st in program.statements) {
            val whole = Intervals.rewrite(st)
            val rules = expandChoiceBounds(whole).map(projections::rewrite)
            out += rules
            if (hasOwnBody(whole, externals)) ownBodies[rules.first()] = rules.getOrNull(1).toOption()
        }
        out += projections.rules
        out += strongNegationConstraints(out)
        return CoreProgram(out, ownBodies, assignable)
    }

    /**
     * Whether [st] is a choice rule for some of the predicates [externals] whose body is an atom of its own
     * in gringo's output: a choice with bounds, or with several elements of which one has a condition (or an
     * interval, which stands for one). `1 {a} :- a.` is `x :- a.` and `{a} :- x.`, a loop, which defines
     * `a`, whereas `{a} :- a.` is a tautology, which does not (issue #34). That matters only for `#external`
     * atoms, and only for those whose value is or can become other than false (see `externalValues` in [Grounder]).
     */
    private fun hasOwnBody(st: Statement, externals: Set<Signature>): Boolean {
        val head = (st as? Rule)?.head as? Choice ?: return false
        if (head.elements.none { it.atom.signature in externals }) return false
        return head.lower != null || head.upper != null ||
            head.elements.size > 1 && head.elements.any { e -> e.condition.isNotEmpty() || e.atom.args.any { it.hasInterval() } }
    }

    // ------------------------------------------------------------------------------------------

    private fun expandChoiceBounds(st: Statement): List<Statement> {
        if (st !is Rule) return listOf(st)
        val head = st.head as? Choice ?: return listOf(st)
        if (head.lower == null && head.upper == null) return listOf(st)
        val elements = head.elements.map { e ->
            AggregateElement(listOf(atomKey(e.atom)), listOf(AtomLiteral(e.atom)) + e.condition)
        }
        val count = Aggregate(AggFunction.COUNT, elements, head.lower, head.upper)
        return listOf(
            Rule(Choice(head.elements), st.body + definedBounds(head, st.body)),
            Rule(null, st.body + AggregateLiteral(count, negated = true)),
        )
    }

    /**
     * Tests that are true iff the bounds of [head] have values: an instance with an undefined bound is
     * dropped, with its choice, as in gringo (`{a} X/0 :- d(X).`, issue #33). A bound with a variable
     * that does not occur in [body] needs none, since the constraint for the bounds is then unsafe.
     */
    private fun definedBounds(head: Choice, body: List<Literal>): List<Literal> {
        val bounds = listOfNotNull(head.lower, head.upper).map { it.term }.filter(::containsArithmetic)
        if (bounds.isEmpty()) return emptyList()
        // Not those of aggregate elements alone: they are local, whatever their names.
        val variables = body.flatMapTo(HashSet()) { l ->
            if (l is AggregateLiteral) listOfNotNull(l.aggregate.lower, l.aggregate.upper).flatMap { it.term.variables() } else l.variables()
        }
        // `t <= t`, unlike `t = t`, binds no variable.
        return bounds.filter { variables.containsAll(it.variables()) }.map { Comparison(it, CmpOp.LE, it) }
    }

    /** [statement] without the tests of [definedBounds], for messages. */
    fun withoutBoundTests(statement: Statement): Statement {
        if (statement !is Rule || statement.head !is Choice) return statement
        // Only [definedBounds] puts one instance of a term on both sides; the parser does not.
        val body = statement.body.filterNot { it is Comparison && it.op == CmpOp.LE && it.left === it.right }
        return if (body.size == statement.body.size) statement else Rule(statement.head, body)
    }

    /** A term uniquely identifying an atom, used as aggregate tuple when counting chosen atoms. */
    private fun atomKey(atom: Atom): Term = Term.Fn("", listOf(Term.Str(atom.predicate)) + atom.args)

    // ------------------------------------------------------------------------------------------

    private class Projections {
        val rules = ArrayList<Statement>()
        private val known = HashMap<Pair<Atom, List<String>>, Atom>()

        fun rewrite(st: Statement): Statement = when (st) {
            is Rule -> Rule(
                when (val h = st.head) {
                    is Choice -> h.copy(elements = h.elements.map { it.copy(condition = lits(it.condition)) })
                    else -> h
                },
                lits(st.body),
            )
            is WeakConstraint -> st.copy(body = lits(st.body))
            is ShowDirective -> st
        }

        private fun lits(ls: List<Literal>): List<Literal> = ls.map { lit ->
            when (lit) {
                is AtomLiteral -> if (lit.negated) AtomLiteral(project(lit.atom), true) else lit
                is Comparison -> lit
                is AggregateLiteral -> lit.copy(
                    aggregate = lit.aggregate.copy(
                        elements = lit.aggregate.elements.map { it.copy(condition = lits(it.condition)) },
                    ),
                )
            }
        }

        private fun project(atom: Atom): Atom {
            val vars = atom.variables()
            if (vars.none { it.startsWith("_") }) return atom
            val keep = vars.filterNot { it.startsWith("_") }.sorted()
            // Canonicalise anonymous names so identical projections are shared.
            var n = 0
            val renaming = HashMap<String, String>()
            val canonical = atom.copy(
                args = atom.args.map { t ->
                    t.rename { v -> if (v.startsWith("_")) renaming.getOrPut(v) { "_p${++n}" } else v }
                },
            )
            return known.getOrPut(canonical to keep) {
                val aux = Atom("${AUX_PREFIX}proj${known.size + 1}", keep.map { Term.Var(it) })
                rules += Rule(Disjunction(listOf(aux)), listOf(AtomLiteral(canonical)))
                aux
            }
        }
    }

    private fun Term.rename(f: (String) -> String): Term = when (this) {
        is Term.Var -> Term.Var(f(name))
        is Term.Fn -> Term.Fn(name, args.map { it.rename(f) })
        is Term.BinOp -> Term.BinOp(op, left.rename(f), right.rename(f))
        is Term.Minus -> Term.Minus(arg.rename(f))
        is Term.Abs -> Term.Abs(arg.rename(f))
        is Term.Interval -> Term.Interval(from.rename(f), to.rename(f))
        else -> this
    }

    // ------------------------------------------------------------------------------------------

    private fun strongNegationConstraints(statements: List<Statement>): List<Statement> {
        val negated = LinkedHashSet<Signature>()
        for (st in statements) for (occurrence in st.atoms()) {
            val atom = occurrence.first
            if (atom.predicate.startsWith("-")) negated += atom.signature
        }
        return negated.map { sig ->
            val vars = (1..sig.arity).map { Term.Var("X$it") }
            Rule(
                null,
                listOf(
                    AtomLiteral(Atom(sig.name.removePrefix("-"), vars)),
                    AtomLiteral(Atom(sig.name, vars)),
                ),
            )
        }
    }
}
