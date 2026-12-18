package io.kasp.module

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import io.kasp.syntax.Atom
import io.kasp.syntax.Signature
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder

/*
 * Join push-down (semi-joins): which facts of an input relation can take part in a join?
 *
 * In `r(X) :- emp(X, D), dept(D, sales).` a fact emp(x, d) can only be used if some atom
 * dept(d, sales) is true. When no rule derives dept, its true atoms are exactly its facts, so
 * the emp facts whose D is not the first argument of a dept(_, sales) fact are only used in
 * rule instances whose body is false in every answer set. Dropping them, like dropping the facts
 * that no selection matches (see PushDown.kt), changes neither the shown atoms nor the number of
 * answer sets nor their costs, provided the relation itself is hidden (the same conditions as
 * for selections).
 *
 * So a use of a relation in a body also restricts it by the positive atoms of the same body
 * (and, for a choice element, of its condition) that share a variable with it: a semi-join
 * (SemiJoin). Aggregates and negated atoms never restrict: `#count{...} = 0` and `not q(D)` hold
 * when the partner has no atom. kasp resolves a semi-join into the set of values that the
 * partner's facts have in the joined column (ArgumentIn), once every input that can produce the
 * partner's facts has been read, and hands it to the source with the selection. The values are
 * computed from the facts actually read, so the push-down stays sound even when the data change
 * between two reads. A source translates each value like an equality with a constant, so the
 * term equality of the join is respected: a value it cannot express exactly or as a superset
 * leaves the membership out, and too many values (more than the limit) leave it out as well.
 */

/**
 * A semi-join of one use of a relation: the variable at [position] of the use is also the
 * argument at [partnerPosition] of a positive atom of [partner] in the same body, and that atom
 * has the [partnerConditions] (its constants and comparisons with constants).
 */
internal data class SemiJoin(
    val position: Int,
    val partner: Signature,
    val partnerPosition: Int,
    val partnerConditions: List<ArgumentCondition>,
)

/** One use of a relation: the [conditions] and [joins] that a fact must satisfy to match it. */
internal data class Alternative(val conditions: List<ArgumentCondition>, val joins: List<SemiJoin>)

/** The facts of a relation that the rules can use, before the semi-joins are resolved. */
internal sealed interface JoinPlan {
    /** Every fact may be needed. */
    data object All : JoinPlan

    /** Only facts that satisfy at least one of the [alternatives]; none when there are none. */
    data class AnyOf(val alternatives: List<Alternative>) : JoinPlan
}

/** The relations whose values the plan joins with, other than [self]. */
internal fun JoinPlan.partners(self: String): Set<Signature> = when (this) {
    JoinPlan.All -> emptySet()
    is JoinPlan.AnyOf -> alternatives.flatMapTo(LinkedHashSet()) { a -> a.joins.map { it.partner } }.filterTo(LinkedHashSet()) { it.name != self }
}

/**
 * The selection of this plan, with each semi-join replaced by the values that [values] gives for
 * it, or left out where it gives [None] (the partner is not read yet, or has too many values).
 * An alternative with a membership that no value satisfies can match no fact and is dropped;
 * memberships of one alternative on the same argument are intersected.
 */
internal fun JoinPlan.resolve(values: (SemiJoin) -> Option<Set<Term>>): Selection = when (this) {
    JoinPlan.All -> Selection.All
    is JoinPlan.AnyOf -> {
        val resolved = alternatives.mapNotNull { alternative ->
            val memberships = alternative.joins
                .mapNotNull { join -> values(join).getOrNull()?.let { join.position to it } }
                .groupBy({ it.first }, { it.second })
                .toSortedMap()
                .map { (position, sets) -> ArgumentIn(position, sets.reduce { a, b -> a intersect b }) }
            if (memberships.any { it.values.isEmpty() }) null else alternative.conditions to memberships
        }
        if (resolved.any { (conditions, memberships) -> conditions.isEmpty() && memberships.isEmpty() }) {
            Selection.All
        } else {
            minimal(resolved).let { alternatives -> Selection.AnyOf(alternatives.map { it.first }, alternatives.map { it.second }) }
        }
    }
}

/** Drops alternatives implied by another: `A or (A and B)` is `A`. */
private fun minimal(
    alternatives: List<Pair<List<ArgumentCondition>, List<ArgumentIn>>>,
): List<Pair<List<ArgumentCondition>, List<ArgumentIn>>> {
    val distinct = alternatives.map { (c, m) -> c.toSet() to m.toSet() }.distinct()
    return distinct
        .filterNot { a -> distinct.any { b -> b != a && a.first.containsAll(b.first) && a.second.containsAll(b.second) } }
        .map { (c, m) -> c.toList() to m.toList() }
}

/** Whether [atom] satisfies [conditions], compared as the grounder compares terms. */
internal fun satisfies(atom: Atom, conditions: List<ArgumentCondition>): Boolean =
    conditions.all { c -> atom.args.getOrNull(c.position)?.let { c.op.holds(TermOrder.compare(it, c.value)) } ?: false }

/** A source as the join scheduler sees it. */
internal class ScheduledSource<S>(
    val source: S,
    /** The relation it reads, if it reads one. */
    val predicate: String?,
    /** Whether it produces only atoms of [predicate] and understands memberships. */
    val joining: Boolean,
)

/**
 * Reads [sources] so that a source that joins with another relation is read after the inputs
 * that produce that relation, and returns the atoms of each source, in the order of [sources].
 *
 * Sources that do not join (or may produce atoms of any relation) are read first, in their
 * order. Then a joining source is read as soon as every relation it joins with is complete: no
 * source still to be read produces it. When none is (the sources join with each other), the one
 * whose uses have the most constant conditions and joins with complete relations is read first,
 * with the joins it can resolve; the other side then gets its values. [known] are the facts available before any source is read
 * (the object inputs). [plan] gives the plan of a relation and [signatures] the relations of
 * the program by name. A partner with more than [limit] values is not pushed.
 */
internal fun <S> readScheduled(
    sources: List<ScheduledSource<S>>,
    known: Collection<Atom>,
    signatures: Map<String, List<Signature>>,
    plan: (Signature) -> JoinPlan,
    limit: Int,
    read: (S, selection: (arity: Int) -> Selection) -> Collection<Atom>,
): List<Collection<Atom>> {
    val facts = HashMap<Signature, MutableList<Atom>>()
    fun record(atoms: Collection<Atom>) = atoms.forEach { facts.getOrPut(it.signature) { ArrayList() } += it }
    record(known)
    val partners = sources.map { s ->
        if (!s.joining || s.predicate == null) emptySet() else signatures[s.predicate].orEmpty().flatMapTo(LinkedHashSet()) { plan(it).partners(s.predicate) }
    }
    val results = arrayOfNulls<Collection<Atom>>(sources.size)
    val pending = sources.indices.toMutableList()

    fun complete(relation: Signature): Boolean =
        pending.none { i -> !sources[i].joining || sources[i].predicate == null || sources[i].predicate == relation.name }

    val cache = HashMap<SemiJoin, Option<Set<Term>>>()
    fun values(join: SemiJoin): Option<Set<Term>> =
        if (!complete(join.partner)) {
            None
        } else {
            cache.getOrPut(join) {
                facts[join.partner].orEmpty().asSequence()
                    .filter { satisfies(it, join.partnerConditions) }
                    .map { it.args[join.partnerPosition] }
                    .distinct()
                    .take(limit + 1)
                    .toSet()
                    .let { if (it.size > limit) None else Some(it) }
            }
        }

    fun run(i: Int) {
        pending.remove(i)
        val s = sources[i]
        // A join with the relation itself (or with no partner read yet) is not resolved: its
        // values are the facts being read.
        val atoms = read(s.source) { arity ->
            s.predicate?.let { p ->
                plan(Signature(p, arity)).resolve { join -> if (partners[i].isEmpty() || join.partner.name == p) None else values(join) }
            } ?: Selection.All
        }
        results[i] = atoms
        record(atoms)
    }

    /**
     * How narrow a read of source [i] would be now: the fewest constant conditions and joins with
     * complete partners of any alternative (`-1` when a plan reads everything), at best over the
     * arities. `maxBy` keeps the first of equals, so ties go to the source added first.
     */
    fun selectivity(i: Int): Int = signatures[sources[i].predicate].orEmpty().maxOfOrNull { signature ->
        when (val p = plan(signature)) {
            JoinPlan.All -> -1
            is JoinPlan.AnyOf -> p.alternatives.minOfOrNull { a ->
                a.conditions.size + a.joins.count { it.partner.name != sources[i].predicate && complete(it.partner) }
            } ?: Int.MAX_VALUE
        }
    } ?: -1

    sources.indices.filter { partners[it].isEmpty() }.forEach(::run)
    while (pending.isNotEmpty()) {
        val ready = pending.firstOrNull { i -> partners[i].all(::complete) }
        run(ready ?: pending.maxBy(::selectivity))
    }
    return results.map { it!! }
}
