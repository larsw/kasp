package io.kasp.module

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import io.kasp.KaspInternalApi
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
import io.kasp.syntax.isGround

/*
 * Selection push-down: which rows of an input relation can the rules of a module use at all?
 *
 * A relation read from a database or a SPARQL store becomes facts. When the relation is not
 * shown in answer sets, a fact that no rule can match is an isolated true atom: dropping it
 * changes neither the shown atoms nor the number of answer sets nor their costs. So a source
 * may skip the rows that no use of the relation can match. The analysis below finds, for every
 * use, the conditions that a matching fact must satisfy (constants in argument positions,
 * comparisons of an argument's variable with a constant in the same body), and the source may
 * filter on the disjunction of these conjunctions. The rules re-apply their own conditions, so
 * a source that pushes only some of them, or none, still gives the same answer sets.
 */

/** A condition `argument op value` on the argument at [position] (from 0) of a relation's facts. */
@KaspInternalApi
public data class ArgumentCondition(val position: Int, val op: CmpOp, val value: Term) {
    override fun toString(): String = "#$position ${op.symbol} $value"
}

/**
 * The facts of an input relation that the rules of a module can use, computed when the module
 * is solved and handed to selective sources (see [io.kasp.AspModule.selectiveSource]).
 */
@KaspInternalApi
public sealed interface Selection {
    /** Every fact may be needed: read the whole relation. */
    public data object All : Selection

    /**
     * Only facts that satisfy every condition of at least one of the [alternatives] can be used;
     * with no alternatives, no fact can be used. Each alternative has at least one condition.
     */
    public data class AnyOf(val alternatives: List<List<ArgumentCondition>>) : Selection
}

/**
 * The alternatives of this selection after translating every condition with [translate], for
 * generating a query. A condition that [translate] cannot express ([None]) is left out, which
 * only weakens the filter; an alternative left without conditions means that every row is
 * needed. Returns [None] when the whole relation must be read, and `Some(emptyList())` when no
 * row is needed.
 */
@KaspInternalApi
public fun <T> Selection.pushable(translate: (ArgumentCondition) -> Option<T>): Option<List<List<T>>> = when (this) {
    Selection.All -> None
    is Selection.AnyOf -> alternatives
        .map { conditions -> conditions.mapNotNull { translate(it).getOrNull() } }
        .let { translated -> if (translated.any { it.isEmpty() }) None else Some(translated.distinct()) }
}

/**
 * The facts of [signature] that the rules of [program] can use. The relation is read whole
 * ([Selection.All]) when its facts are shown in answer sets (no `#show`, or `#show` of the
 * relation), when it is in [protected] (read back as objects), when a rule derives it (it
 * occurs in a head), when it occurs under default negation or in an aggregate, or when its
 * classical negation occurs (which adds the constraint `:- p(X), -p(X).`). Otherwise
 * every positive use in a rule body, constraint, weak constraint or choice condition must
 * restrict it by a constant argument or a comparison with a constant; one unrestricted use
 * gives [Selection.All].
 */
internal fun selectionOf(program: Program, signature: Signature, protected: Set<String> = emptySet()): Selection {
    if (signature.name in protected || isShown(program, signature) || hasComplement(program, signature)) return Selection.All
    val uses = program.statements.flatMap { usesIn(it, signature) }
    return when {
        uses.any { it is Use.Blocking } -> Selection.All
        else -> {
            val alternatives = uses.map { (it as Use.Restricted).conditions }
            if (alternatives.any { it.isEmpty() }) Selection.All else Selection.AnyOf(minimal(alternatives))
        }
    }
}

/** Whether atoms of [signature] are reported in answer sets, by the rule the grounder uses. */
private fun isShown(program: Program, signature: Signature): Boolean {
    val shows = program.statements.filterIsInstance<ShowDirective>()
    return shows.isEmpty() || shows.any { it.signature == signature }
}

/** Whether `-p` (or `p`, for `-p`) occurs: core rewriting then adds a constraint that uses the relation. */
private fun hasComplement(program: Program, signature: Signature): Boolean {
    val complement = Signature(
        if (signature.name.startsWith("-")) signature.name.removePrefix("-") else "-${signature.name}",
        signature.arity,
    )
    return program.statements.any { st -> st.atoms().any { (atom, _) -> atom.signature == complement } }
}

private sealed interface Use {
    /** A use whose matching facts are unknown: under negation, in an aggregate, or a head. */
    data object Blocking : Use

    /** A positive use: a fact can only match it if it satisfies all [conditions]. */
    data class Restricted(val conditions: List<ArgumentCondition>) : Use
}

private fun usesIn(statement: Statement, signature: Signature): List<Use> = when (statement) {
    is Rule -> {
        val heads = when (val h = statement.head) {
            is Disjunction -> h.atoms
            is Choice -> h.elements.map { it.atom }
            null -> emptyList()
        }
        val bodyComparisons = statement.body.filterIsInstance<Comparison>()
        val conditionUses = (statement.head as? Choice)?.elements.orEmpty()
            .flatMap { literalUses(it.condition, it.condition.filterIsInstance<Comparison>() + bodyComparisons, signature) }
        heads.filter { it.signature == signature }.map { Use.Blocking } +
            literalUses(statement.body, bodyComparisons, signature) + conditionUses
    }
    is WeakConstraint -> literalUses(statement.body, statement.body.filterIsInstance<Comparison>(), signature)
    is ShowDirective -> emptyList()
}

private fun literalUses(literals: List<Literal>, comparisons: List<Comparison>, signature: Signature): List<Use> =
    literals.flatMap { literal ->
        when (literal) {
            is AtomLiteral -> when {
                literal.atom.signature != signature -> emptyList()
                literal.negated -> listOf(Use.Blocking)
                else -> listOf(Use.Restricted(conditionsOf(literal.atom, comparisons)))
            }
            is Comparison -> emptyList()
            is AggregateLiteral -> literal.aggregate.elements
                .flatMap { e -> e.condition.filterIsInstance<AtomLiteral>() }
                .filter { it.atom.signature == signature }
                .map { Use.Blocking }
        }
    }

/** Conditions a fact must satisfy to match [atom] in a body with the given [comparisons]. */
private fun conditionsOf(atom: Atom, comparisons: List<Comparison>): List<ArgumentCondition> =
    atom.args.flatMapIndexed { position, arg ->
        when {
            isConstant(arg) -> listOf(ArgumentCondition(position, CmpOp.EQ, arg))
            arg is Term.Var -> comparisons.mapNotNull { c ->
                when {
                    c.left == arg && isConstant(c.right) -> ArgumentCondition(position, c.op, c.right)
                    c.right == arg && isConstant(c.left) -> ArgumentCondition(position, c.op.flip(), c.left)
                    else -> null
                }
            }
            else -> emptyList()
        }
    }.distinct()

private fun isConstant(term: Term): Boolean = term.isGround && term != Term.Inf && term != Term.Sup

/** Drops alternatives implied by another: `A or (A and B)` is `A`. */
private fun minimal(alternatives: List<List<ArgumentCondition>>): List<List<ArgumentCondition>> {
    val distinct = alternatives.map { it.toSet() }.distinct()
    return distinct
        .filterNot { a -> distinct.any { b -> b != a && a.containsAll(b) } }
        .map { it.toList() }
}
