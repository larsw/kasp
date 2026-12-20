package io.kasp.ground

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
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

    fun split(statement: Statement): Statement = mapBody(statement) { l ->
        guards(l).fold({ listOf(l) }) { (lower, upper) ->
            val (s, t) = lower.aggregate.lower!! to upper.aggregate.upper!!
            when {
                s.op == CmpOp.EQ && t.op == CmpOp.EQ -> listOf(
                    lower, upper,
                    // Tests s = t without binding a variable.
                    Comparison(s.term, CmpOp.LE, t.term), Comparison(s.term, CmpOp.GE, t.term),
                )
                s.op == CmpOp.EQ -> listOf(lower, Comparison(s.term, t.op, t.term))
                else -> listOf(upper, Comparison(s.term, s.op, t.term))
            }
        }
    }

    /**
     * The statement with such aggregates written as gringo does, `s = #agg{...}, #agg{...} op t`. That
     * keeps the instances that the comparisons of [split] drop: they never hold, but whether a rule
     * defines an external atom must not depend on that (see `ExternalDecisions` in [Grounder]).
     */
    fun twice(statement: Statement): Statement = mapBody(statement) { l ->
        guards(l).fold({ listOf(l) }) { (lower, upper) -> listOf(lower, upper) }
    }

    private fun mapBody(statement: Statement, f: (Literal) -> List<Literal>): Statement = when (statement) {
        is Rule -> statement.copy(body = statement.body.flatMap(f))
        is WeakConstraint -> statement.copy(body = statement.body.flatMap(f))
        is ShowDirective -> statement
    }

    /** The aggregate with its lower and with its upper guard only, if it has two guards and one is `=`. */
    private fun guards(l: Literal): Option<Pair<AggregateLiteral, AggregateLiteral>> {
        if (l !is AggregateLiteral || l.negated) return None
        val ops = listOfNotNull(l.aggregate.lower, l.aggregate.upper).map { it.op }
        if (ops.size < 2 || CmpOp.EQ !in ops) return None
        return Some(l.copy(aggregate = l.aggregate.copy(upper = null)) to l.copy(aggregate = l.aggregate.copy(lower = null)))
    }
}
