package io.kasp.ground

import io.kasp.syntax.AggFunction
import io.kasp.syntax.Atom
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder

/** Kind of a ground rule head. */
internal enum class HeadKind { DISJUNCTIVE, CHOICE, CONSTRAINT }

/** Ground conjunction: atom ids in [pos] must be true, those in [neg] false, and [aggs] hold. */
internal data class GBody(val pos: List<Int>, val neg: List<Int>, val aggs: List<GAggLit>) {
    val isEmpty: Boolean get() = pos.isEmpty() && neg.isEmpty() && aggs.isEmpty()

    operator fun plus(other: GBody): GBody = GBody(
        (pos + other.pos).distinct().sorted(),
        (neg + other.neg).distinct().sorted(),
        (aggs + other.aggs).distinct(),
    )

    companion object {
        val EMPTY: GBody = GBody(emptyList(), emptyList(), emptyList())
    }
}

/**
 * Ground rule. For [HeadKind.DISJUNCTIVE] the head is a disjunction (a single atom for normal
 * rules), for [HeadKind.CHOICE] it is a single freely-choosable atom, for constraints it is empty.
 */
internal data class GRule(val kind: HeadKind, val head: List<Int>, val body: GBody) {
    /**
     * Computed once, where the rule is made, which may be another thread than the one that puts it in
     * a set. The bits are mixed (murmur3 fmix32): the hash of a list of a few small ids takes few
     * values, and large programs have many rules with such bodies.
     */
    private val hash: Int = run {
        var h = kind.ordinal
        for (id in head) h = mix(h * 31 + id)
        for (id in body.pos) h = mix(h * 31 + id)
        h = mix(h + 1)
        for (id in body.neg) h = mix(h * 31 + id)
        if (body.aggs.isEmpty()) h else mix(h * 31 + body.aggs.hashCode())
    }

    override fun hashCode(): Int = hash

    private fun mix(value: Int): Int {
        var h = value
        h = (h xor (h ushr 16)) * -0x7a143595
        h = (h xor (h ushr 13)) * -0x3d4d51cb
        return h xor (h ushr 16)
    }
}

internal data class GAggLit(val aggregate: GAggregate, val negated: Boolean)

/** Ground aggregate with normalized guards `AGG op value`. */
internal data class GAggregate(val function: AggFunction, val elements: List<GAggElement>, val guards: List<GGuard>)

internal data class GGuard(val op: CmpOp, val value: Term)

/** The value of a `#min` (or `#max`) whose true elements have the weights of [tuples]: `#sup` (`#inf`) if there are none. */
internal fun extremeOf(fn: AggFunction, tuples: Collection<List<Term>>): Term =
    if (fn == AggFunction.MIN) {
        tuples.minOfWithOrNull(TermOrder) { it.first() } ?: Term.Sup
    } else {
        tuples.maxOfWithOrNull(TermOrder) { it.first() } ?: Term.Inf
    }

internal data class GAggElement(val tuple: List<Term>, val pos: List<Int>, val neg: List<Int>) {
    val isUnconditional: Boolean get() = pos.isEmpty() && neg.isEmpty()
}

/** Ground weak constraint; violations are counted once per distinct `(weight, level, key)`. */
internal data class GWeak(val body: GBody, val weight: Long, val level: Long, val key: List<Term>)

/**
 * Result of grounding. Atom ids index into [atoms]; [certain] atoms are facts (true in every
 * answer set); [shown] tells which atoms appear in reported answer sets.
 */
internal class GroundProgram(
    val atoms: List<Atom>,
    val certain: BooleanArray,
    val shown: BooleanArray,
    val rules: List<GRule>,
    val weak: List<GWeak>,
    /** A constraint with an empty ground body was derived: there are no answer sets. */
    val inconsistent: Boolean,
) {
    val size: Int get() = atoms.size

    override fun toString(): String = buildString {
        fun body(b: GBody): String = buildList {
            b.pos.forEach { add(atoms[it].toString()) }
            b.neg.forEach { add("not ${atoms[it]}") }
            b.aggs.forEach { (val aggregate, val negated) ->
                val elems = aggregate.elements.joinToString(";") { (val tuple, val pos, val neg) ->
                    val cond = pos.map { atoms[it].toString() } + neg.map { "not ${atoms[it]}" }
                    tuple.joinToString(",") + if (cond.isEmpty()) "" else ":" + cond.joinToString(",")
                }
                val guards = aggregate.guards.joinToString("") { (val op, val value) -> "${op.symbol}$value" }
                add((if (negated) "not " else "") + "${aggregate.function.symbol}{$elems}$guards")
            }
        }.joinToString(", ")

        atoms.indices.filter { certain[it] }.forEach { appendLine("${atoms[it]}.") }
        for ((val kind, val head1 = head, val body) in rules) {
            val head = when (kind) {
                HeadKind.DISJUNCTIVE -> head1.joinToString(" | ") { atoms[it].toString() }
                HeadKind.CHOICE -> "{${atoms[head1.single()]}}"
                HeadKind.CONSTRAINT -> ""
            }
            val b = body(body)
            appendLine(
                when {
                    b.isEmpty() -> "$head."
                    head.isEmpty() -> ":- $b."
                    else -> "$head :- $b."
                },
            )
        }
        for ((val body, val weight, val level, val key1 = key) in weak) {
            val key = if (key1.isEmpty()) "" else "," + key1.joinToString(",")
            appendLine(":~ ${body(body)}. [$weight@$level$key]")
        }
        // A constraint that always fires, written so that the output parses again (`:- .` does not).
        if (inconsistent) appendLine(":- 1 = 1.")
    }
}
