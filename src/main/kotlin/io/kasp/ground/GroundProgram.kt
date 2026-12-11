package io.kasp.ground

import io.kasp.syntax.AggFunction
import io.kasp.syntax.Atom
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term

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
internal data class GRule(val kind: HeadKind, val head: List<Int>, val body: GBody)

internal data class GAggLit(val aggregate: GAggregate, val negated: Boolean)

/** Ground aggregate with normalised guards `AGG op value`. */
internal data class GAggregate(val function: AggFunction, val elements: List<GAggElement>, val guards: List<GGuard>)

internal data class GGuard(val op: CmpOp, val value: Term)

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
            b.aggs.forEach { a ->
                val elems = a.aggregate.elements.joinToString(";") { e ->
                    val cond = e.pos.map { atoms[it].toString() } + e.neg.map { "not ${atoms[it]}" }
                    e.tuple.joinToString(",") + if (cond.isEmpty()) "" else ":" + cond.joinToString(",")
                }
                val guards = a.aggregate.guards.joinToString("") { "${it.op.symbol}${it.value}" }
                add((if (a.negated) "not " else "") + "${a.aggregate.function.symbol}{$elems}$guards")
            }
        }.joinToString(", ")

        atoms.indices.filter { certain[it] }.forEach { appendLine("${atoms[it]}.") }
        for (r in rules) {
            val head = when (r.kind) {
                HeadKind.DISJUNCTIVE -> r.head.joinToString(" | ") { atoms[it].toString() }
                HeadKind.CHOICE -> "{${atoms[r.head.single()]}}"
                HeadKind.CONSTRAINT -> ""
            }
            val b = body(r.body)
            appendLine(
                when {
                    b.isEmpty() -> "$head."
                    head.isEmpty() -> ":- $b."
                    else -> "$head :- $b."
                },
            )
        }
        for (w in weak) {
            val key = if (w.key.isEmpty()) "" else "," + w.key.joinToString(",")
            appendLine(":~ ${body(w.body)}. [${w.weight}@${w.level}$key]")
        }
        // A constraint that always fires, written so that the output parses again (`:- .` does not).
        if (inconsistent) appendLine(":- 1 = 1.")
    }
}
