package io.kasp.ground

import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Literal
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Statement
import io.kasp.syntax.WeakConstraint

/**
 * Aggregates with two guards, one of them `=`, split so that neither guard needs the variable that
 * the other assigns (issue #27: in `X = #count{...} < X+1`, X has no value before the aggregate is
 * evaluated). As in gringo, the guards are two conditions on the same elements, planned one by one:
 *  - `s = #agg{...} op t` becomes `s = #agg{...}, s op t`: if the aggregate equals s, then it compares
 *    with t as s does. (gringo writes `s = #agg{...}, #agg{...} op t`, with the same answer sets; the
 *    comparison needs no second aggregate in the ground program.)
 *  - `s = #agg{...} = t` becomes `s = #agg{...}, #agg{...} = t`: either guard may be the one that
 *    assigns a variable, and neither binds one that occurs in the elements, as `s = t` would
 *    (`1 = #count{a : q(X)} = X` is unsafe). `s <= t, s >= t` then drop the
 *    instances whose two values differ, which the two aggregates alone would keep.
 *
 * A negated aggregate assigns nothing and is left as it is: its guards are one condition.
 */
internal object AggregateGuards {

    fun split(statement: Statement): Statement = when (statement) {
        is Rule -> statement.copy(body = statement.body.flatMap(::split))
        is WeakConstraint -> statement.copy(body = statement.body.flatMap(::split))
        is ShowDirective -> statement
    }

    private fun split(l: Literal): List<Literal> {
        if (l !is AggregateLiteral || l.negated) return listOf(l)
        val lower = l.aggregate.lower ?: return listOf(l)
        val upper = l.aggregate.upper ?: return listOf(l)
        val withLower = l.copy(aggregate = l.aggregate.copy(upper = null))
        val withUpper = l.copy(aggregate = l.aggregate.copy(lower = null))
        return when {
            lower.op == CmpOp.EQ && upper.op == CmpOp.EQ -> listOf(
                withLower, withUpper,
                // Tests s = t without binding a variable.
                Comparison(lower.term, CmpOp.LE, upper.term), Comparison(lower.term, CmpOp.GE, upper.term),
            )
            lower.op == CmpOp.EQ -> listOf(withLower, Comparison(lower.term, upper.op, upper.term))
            upper.op == CmpOp.EQ -> listOf(withUpper, Comparison(lower.term, lower.op, upper.term))
            else -> listOf(l)
        }
    }
}
