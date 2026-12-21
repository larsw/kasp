package io.kasp.ground

import arrow.core.Option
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
    /**
     * For a program whose external atoms can be assigned: those that are external, each with the value that
     * its declaration gives it, or none if that is `free`. Here each of them is a choice, whatever the value.
     */
    val externals: Map<Atom, Option<Boolean>> = emptyMap(),
) {
    val size: Int get() = atoms.size

    /** The id of each atom. */
    val ids: Map<Atom, Int> by lazy { atoms.withIndex().associate { (id, atom) -> atom to id } }

    /**
     * This program with the atoms and rules of [old] first, numbered as there, if [old] is a bottom of it, and
     * neither has weak constraints; else `null`. It is a bottom if
     *  - its atoms are here, and each is a fact in both programs or in neither;
     *  - its rules are here, unchanged;
     *  - no other rule here has one of its atoms in the head;
     *  - this program is inconsistent if it is.
     *
     * Its atoms then split this program (Lifschitz and Turner, "Splitting a logic program", ICLP 1994): an
     * answer set of this program, restricted to them, is one of [old]. So whatever follows from [old] holds
     * here too, and its atoms have the same rules, and so the same supports and loops, in both programs.
     */
    fun continuing(old: GroundProgram): GroundProgram? {
        if (weak.isNotEmpty() || old.weak.isNotEmpty() || old.inconsistent && !inconsistent) return null
        var next = old.size
        val newId = IntArray(size) { old.ids[atoms[it]] ?: next++ }
        // Every atom of [old] is here iff the others are the rest.
        if (next != size || atoms.indices.any { newId[it] < old.size && certain[it] != old.certain[newId[it]] }) return null
        // Many additions leave the numbers of the old atoms and the order of the old rules as they were.
        val same = atoms.indices.all { newId[it] == it }
        var first = 0
        if (same) while (first < minOf(rules.size, old.rules.size) && rules[first] == old.rules[first]) first++
        val missing = HashSet(old.rules.subList(first, old.rules.size))
        val added = ArrayList<GRule>()
        for (r in rules.subList(first, rules.size)) {
            val rule = if (same) r else r.renumbered(newId)
            if (missing.remove(rule)) continue
            if (rule.head.any { it < old.size }) return null
            added += rule
        }
        if (missing.isNotEmpty()) return null
        if (same && first == old.rules.size) return this
        val from = IntArray(size).also { for (i in newId.indices) it[newId[i]] = i }
        fun flags(of: BooleanArray) = BooleanArray(size) { of[from[it]] }
        return GroundProgram(from.map { atoms[it] }, flags(certain), flags(shown), old.rules + added, weak, inconsistent, externals)
    }

    /** This rule with [newId] of each atom; the grounder also gives each conjunction and head in the order of its atoms' ids. */
    private fun GRule.renumbered(newId: IntArray): GRule {
        fun ids(xs: List<Int>) = xs.map { newId[it] }.sorted()
        val aggs = body.aggs.map { a ->
            a.copy(aggregate = a.aggregate.copy(elements = a.aggregate.elements.map { GAggElement(it.tuple, ids(it.pos), ids(it.neg)) }))
        }
        return GRule(kind, ids(head), GBody(ids(body.pos), ids(body.neg), aggs))
    }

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
