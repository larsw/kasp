package io.kasp.ground

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import arrow.core.getOrElse
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.ArithOp
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Guard
import io.kasp.syntax.Literal
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.elementVariables
import io.kasp.syntax.hasInterval
import io.kasp.syntax.mapTerms
import io.kasp.syntax.variables

/**
 * Solving a sum or difference for a variable, as gringo does. The planner binds a variable only
 * where it is not inside arithmetic: in an argument of a positive literal (`d(X)`, `d(f(X))`), as
 * the side of `X = t` whose other side is bound, or as the variable an aggregate assigns. A rule
 * that is unsafe only because a variable X occurs in a sum or difference (`X+c`, `c+X`, `X-c`,
 * `c-X`, also nested, such as `(X+1)-c`) whose only variable it is, is rewritten where the other
 * side of an equality is bound, as gringo would accept it:
 *  - `t = s(X)` (or `s(X) = t`) becomes `X = s'(t)`, s' the inverse of s: `Y = X+1` becomes `X = Y-1`;
 *  - `s(X)` as an argument of a positive literal, or inside a function term there, becomes a fresh
 *    variable V, and `X = s'(V)` is added: `d(X-1)` becomes `d(V), X = V+1`, `d(f(X+1))` `d(f(V)), X = V-1`;
 *  - `s(X) = #agg{...}` (or `#agg{...} = s(X)`) with X not in the elements becomes
 *    `V = #agg{...}, X = s'(V)`, so that the aggregate assigns V: `X-1 = #count{...}`.
 *
 * gringo solves more (`X*2`, `-X`); those are left unsafe.
 *
 * Both rewritings are exact. A sum or difference is defined only for integers, and for an integer
 * X it equals a value iff X is the inverse of the value, which is undefined (no instance) for a
 * value that is not an integer, as s(X) then equals no X. Integer arithmetic wraps around in both.
 */
internal object LinearSolving {

    /**
     * The statement with the occurrences of the variables in [unbound] solved for, as above, or
     * [None] if none can be. Each rewriting makes a variable of [unbound] bindable.
     */
    fun solve(statement: Statement, unbound: Set<String>): Option<Statement> {
        val body = when (statement) {
            is Rule -> statement.body
            is WeakConstraint -> statement.body
            is ShowDirective -> return None
        }
        val names = HashSet<String>().also { set -> statement.mapTerms { t -> if (t is Term.Var) set += t.name; t } }
        val fresh = generateSequence(1) { it + 1 }.map { "#V$it" }.filter { it !in names }.iterator()
        val solved = body.flatMap { l -> solveLiteral(l, unbound) { Term.Var(fresh.next()) }.getOrElse { listOf(l) } }
        return if (solved == body) {
            None
        } else {
            Some(
                when (statement) {
                    is Rule -> Rule(statement.head, solved)
                    is WeakConstraint -> statement.copy(body = solved)
                    is ShowDirective -> statement
                },
            )
        }
    }

    /** The literals that replace [l], if it has an occurrence to solve for. */
    private fun solveLiteral(l: Literal, unbound: Set<String>, freshVariable: () -> Term.Var): Option<List<Literal>> = when {
        l is Comparison && l.op == CmpOp.EQ && !l.left.hasInterval() && !l.right.hasInterval() ->
            solveEquality(l.left, l.right, unbound).fold({ solveEquality(l.right, l.left, unbound) }, ::Some).map { listOf(it) }
        l is AtomLiteral && !l.negated -> {
            val added = ArrayList<Literal>()
            fun replaced(t: Term): Term = when (t) {
                is Term.Fn -> t.copy(args = t.args.map(::replaced))
                else -> solvable(t, unbound).fold({ t }) { (x, inverse) ->
                    freshVariable().also { v -> added += Comparison(Term.Var(x), CmpOp.EQ, inverse(v)) }
                }
            }
            val args = l.atom.args.map(::replaced)
            if (added.isEmpty()) None else Some(listOf(AtomLiteral(l.atom.copy(args = args))) + added)
        }
        l is AggregateLiteral && !l.negated -> solveGuard(l, unbound, freshVariable)
        else -> None
    }

    /**
     * `V = #agg{...}, X = s'(V)` for `s(X) = #agg{...}` (either guard), if X does not occur in the
     * elements: as for an equality, the aggregate then assigns V.
     */
    private fun solveGuard(l: AggregateLiteral, unbound: Set<String>, freshVariable: () -> Term.Var): Option<List<Literal>> {
        val aggregate = l.aggregate
        val inElements = aggregate.elementVariables()
        fun solved(g: Guard?) = Option.fromNullable(g).filter { it.op == CmpOp.EQ }
            .flatMap { solvable(it.term, unbound) }.filter { (x, _) -> x !in inElements }
        return solved(aggregate.lower).map { (x, inverse) ->
            val v = freshVariable()
            listOf(AggregateLiteral(aggregate.copy(lower = Guard(CmpOp.EQ, v))), Comparison(Term.Var(x), CmpOp.EQ, inverse(v)))
        }.fold({
            solved(aggregate.upper).map { (x, inverse) ->
                val v = freshVariable()
                listOf(AggregateLiteral(aggregate.copy(upper = Guard(CmpOp.EQ, v))), Comparison(Term.Var(x), CmpOp.EQ, inverse(v)))
            }
        }, ::Some)
    }

    /** `X = s'(bound)` for `bound = s(X)`, if `s(X)` ([solvable]) can be solved for X and [bound] has no unbound variable. */
    private fun solveEquality(bound: Term, solvable: Term, unbound: Set<String>): Option<Comparison> =
        if (bound.variables().any { it in unbound }) None
        else solvable(solvable, unbound).map { (x, inverse) -> Comparison(Term.Var(x), CmpOp.EQ, inverse(bound)) }

    /**
     * The variable that [t] can be solved for and the inverse of [t] (X = inverse(v) iff t = v), if
     * [t] is a sum or difference whose only variable is X, unbound (gringo solves no other terms).
     */
    private fun solvable(t: Term, unbound: Set<String>): Option<Pair<String, (Term) -> Term>> {
        if (t !is Term.BinOp) return None
        val x = t.variables().singleOrNull()?.takeIf { it in unbound } ?: return None
        return inverse(t, x).map { x to it }
    }

    /** The inverse of [s] as a function of X, if [s] is X or a sum or difference with X in one operand only, recursively. */
    private fun inverse(s: Term, x: String): Option<(Term) -> Term> {
        if (s == Term.Var(x)) return Some { v -> v }
        if (s !is Term.BinOp || (s.op != ArithOp.PLUS && s.op != ArithOp.MINUS)) return None
        val inLeft = x in s.left.variables()
        if (inLeft == x in s.right.variables()) return None
        return when {
            // l+r = v: l = v-r; l-r = v: l = v+r
            inLeft -> inverse(s.left, x).map { f -> { v: Term -> f(Term.BinOp(if (s.op == ArithOp.PLUS) ArithOp.MINUS else ArithOp.PLUS, v, s.right)) } }
            // l+r = v: r = v-l; l-r = v: r = l-v
            s.op == ArithOp.PLUS -> inverse(s.right, x).map { f -> { v: Term -> f(Term.BinOp(ArithOp.MINUS, v, s.left)) } }
            else -> inverse(s.right, x).map { f -> { v: Term -> f(Term.BinOp(ArithOp.MINUS, s.left, v)) } }
        }
    }
}
