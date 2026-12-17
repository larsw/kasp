package io.kasp.ground

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import arrow.core.raise.Raise
import io.kasp.KaspError
import io.kasp.syntax.AggFunction
import io.kasp.syntax.Atom
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder

/** Upper bound on the number of rules that encode one recursive aggregate. */
private const val MAX_ENCODING_RULES = 1_000_000

/**
 * Positive aggregates whose elements depend positively on the head of their rule (recursive
 * aggregates), with the semantics of gringo/clingo: Ferraris' semantics, in which an aggregate
 * stands for a propositional formula and the reduct keeps the part of the formula that the
 * candidate answer set satisfies.
 *
 * Only convex aggregates are supported: `#count`, and `#sum` with non-negative weights, compared
 * with `<`, `<=`, `=`, `>=`, `>`; `#min` and `#max` with the same comparisons. Such an aggregate
 * is the conjunction of a monotone part (`#count{...} >= k`, `#max{...} >= v`, `#min{...} <= v`)
 * and an antimonotone part (the other direction). For each, Ferraris' semantics agrees with the
 * other common ones (FLP, Son-Pontelli):
 *  - the antimonotone part only needs to hold in the answer set: in the reduct it is either true
 *    or false, like a negative literal. It stays an aggregate literal, which the solver checks
 *    like one;
 *  - the monotone part needs support: in the reduct it holds iff enough of its elements are
 *    derived. It is replaced by an auxiliary atom defined by positive rules over the elements'
 *    conditions (a sequential counter for `#count` and `#sum`, one rule per qualifying element
 *    for `#min` and `#max`), so loops through the aggregate are unfounded sets that the solver
 *    finds with its usual unfounded-set checks.
 *
 * `!=` and negative weights make an aggregate non-convex: the semantics then differ, and kasp
 * rejects them with a [KaspError.GroundingError] rather than pick one.
 */
internal class RecursiveAggregates(
    /** Interns an auxiliary atom as possible and returns its id. */
    private val atom: (Atom) -> Int,
    /** Adds a ground rule. */
    private val rule: (GRule) -> Unit,
    private val raise: Raise<KaspError>,
) {
    /**
     * An encoded aggregate literal: the auxiliary [atoms] (all must be true, each defined by rules)
     * and the antimonotone [rest] of the aggregate, if any.
     */
    class Encoding(val atoms: List<Int>, val rest: Option<GAggregate>)

    private data class Key(val function: AggFunction, val elements: List<GAggElement>, val op: CmpOp, val value: Term)

    /** The truth of the monotone part of an aggregate when it does not need an auxiliary atom. */
    private sealed interface Part {
        data object True : Part
        data object False : Part
        data class Defined(val atom: Int) : Part
    }

    private val cache = HashMap<Key, Part>()
    private var encodings = 0

    /**
     * Encodes [aggregate], a positive literal of the rule [text]; `null` if its monotone part is
     * false (no subset of its elements reaches the bound).
     */
    fun encode(aggregate: GAggregate, text: String): Encoding? {
        val fn = aggregate.function
        if (fn == AggFunction.SUM && aggregate.elements.any { (it.tuple.first() as Term.Num).value < 0 }) {
            raise.raise(KaspError.GroundingError("recursive #sum with a negative weight is not supported (it is not monotone): $text"))
        }
        val monotone = ArrayList<GGuard>()
        val antimonotone = ArrayList<GGuard>()
        // The directions in which the aggregate grows as elements are added: up for the monotone part.
        val (up, strictUp, down) = if (fn == AggFunction.MIN) Triple(CmpOp.LE, CmpOp.LT, CmpOp.GE) else Triple(CmpOp.GE, CmpOp.GT, CmpOp.LE)
        for (g in aggregate.guards) {
            when (g.op) {
                CmpOp.NE -> raise.raise(KaspError.GroundingError("recursive aggregate with '!=' is not supported (it is not convex): $text"))
                CmpOp.EQ -> {
                    monotone += GGuard(up, g.value); antimonotone += GGuard(down, g.value)
                }
                up, strictUp -> monotone += g
                else -> antimonotone += g
            }
        }
        val atoms = ArrayList<Int>()
        for (g in monotone) {
            val part = cache.getOrPut(Key(fn, aggregate.elements, g.op, g.value)) {
                when (fn) {
                    AggFunction.COUNT, AggFunction.SUM -> atLeast(fn, aggregate.elements, g, text)
                    AggFunction.MIN, AggFunction.MAX -> extreme(fn, aggregate.elements, g)
                }
            }
            when (part) {
                Part.True -> Unit
                Part.False -> return null
                is Part.Defined -> atoms += part.atom
            }
        }
        val rest = if (antimonotone.isEmpty()) None else Some(aggregate.copy(guards = antimonotone))
        return Encoding(atoms, rest)
    }

    private fun addRule(head: Int, pos: List<Int>, neg: List<Int> = emptyList()) =
        rule(GRule(HeadKind.DISJUNCTIVE, listOf(head), GBody(pos.distinct().sorted(), neg.distinct().sorted(), emptyList())))

    /** `#max{...} >= v` (or `>`), `#min{...} <= v` (or `<`): some element with a qualifying weight. */
    private fun extreme(fn: AggFunction, elements: List<GAggElement>, g: GGuard): Part {
        val emptyValue = if (fn == AggFunction.MAX) Term.Inf else Term.Sup
        if (g.op.holds(TermOrder.compare(emptyValue, g.value))) return Part.True
        val qualifying = elements.filter { g.op.holds(TermOrder.compare(it.tuple.first(), g.value)) }
        if (qualifying.isEmpty()) return Part.False
        if (qualifying.any { it.isUnconditional }) return Part.True
        val goal = atom(Atom("${AUX_PREFIX}agg${++encodings}", emptyList()))
        for (e in qualifying) addRule(goal, e.pos, e.neg)
        return Part.Defined(goal)
    }

    /**
     * `#count{...} >= k` or `#sum{...} >= k` (non-negative weights), also with `>`: a sequential
     * counter over the distinct tuples. State `c(i,s)` means that the tuples up to the i-th have
     * weight at least s; states that cannot reach the bound any more are left out.
     */
    private fun atLeast(fn: AggFunction, elements: List<GAggElement>, g: GGuard, text: String): Part {
        val bound = (g.value as Term.Num).value
        if (g.op == CmpOp.GT && bound == Long.MAX_VALUE) return Part.False
        var need = if (g.op == CmpOp.GT) bound + 1 else bound
        val open = ArrayList<Pair<List<GAggElement>, Long>>()
        for ((tuple, es) in elements.groupBy { it.tuple }) {
            val w = if (fn == AggFunction.COUNT) 1L else (tuple.first() as Term.Num).value
            if (w <= 0) continue
            if (es.any { it.isUnconditional }) need = if (need < Long.MIN_VALUE + w) Long.MIN_VALUE else need - w else open += es to w
        }
        if (need <= 0) return Part.True
        open.sortByDescending { it.second }
        // remaining[i]: the weight of the tuples from the i-th on, saturated at the bound.
        val remaining = LongArray(open.size + 1)
        for (i in open.indices.reversed()) {
            val w = minOf(need, open[i].second)
            remaining[i] = if (remaining[i + 1] >= need - w) need else remaining[i + 1] + w
        }
        if (remaining[0] < need) return Part.False

        val id = ++encodings
        val goal = atom(Atom("${AUX_PREFIX}agg$id", emptyList()))
        var rules = 0
        fun add(head: Int, pos: List<Int>) {
            addRule(head, pos)
            if (++rules > MAX_ENCODING_RULES) raise.raise(KaspError.GroundingError("recursive aggregate is too large to encode: $text"))
        }
        var states: Map<Long, Int> = emptyMap()
        for ((i, entry) in open.withIndex()) {
            val (es, w) = entry
            val t = tupleAtom(es, id, i)
            val after = remaining[i + 1]
            val next = LinkedHashMap<Long, Int>()
            fun state(s: Long) = next.getOrPut(s) { atom(Atom("${AUX_PREFIX}agg${id}_c", listOf(Term.Num(i.toLong()), Term.Num(s)))) }
            // From the empty prefix (s = 0, always reached) and from each state reached so far.
            for ((s, c) in listOf(0L to -1) + states.toList()) {
                val premises = if (c < 0) listOf(t) else listOf(c, t)
                when {
                    w >= need - s -> add(goal, premises)
                    after >= need - s - w -> add(state(s + w), premises)
                }
                if (c >= 0 && after >= need - s) add(state(s), listOf(c))
            }
            states = next
        }
        return Part.Defined(goal)
    }

    /** An atom that is true iff some element with this tuple has a true condition. */
    private fun tupleAtom(elements: List<GAggElement>, id: Int, index: Int): Int {
        val single = elements.singleOrNull()
        if (single != null && single.pos.size == 1 && single.neg.isEmpty()) return single.pos.single()
        val t = atom(Atom("${AUX_PREFIX}agg${id}_t", listOf(Term.Num(index.toLong()))))
        for (e in elements) addRule(t, e.pos, e.neg)
        return t
    }
}
