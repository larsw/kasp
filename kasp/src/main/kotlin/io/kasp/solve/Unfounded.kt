package io.kasp.solve

import io.kasp.util.IntList

/** A local atom without a source. */
private const val NO_SOURCE = -1

/**
 * Unfounded-set propagation for one head-cycle-free component of the positive dependency graph,
 * with source pointers as in smodels and clasp (Gebser, Kaufmann and Schaub, "Conflict-driven
 * answer set solving", AIJ 2012).
 *
 * The component's atoms are numbered locally from 0. An *entry* is one way to derive an atom:
 * a rule (or one head of a disjunctive rule, with its shifted support) whose head is in the
 * component. Its literal is the rule's support, true iff the body holds (and, for a disjunctive
 * head, the other heads are false), and its *internal* atoms are the positive body atoms in the
 * component.
 *
 * Every atom has at most one *source*, an entry of its own. The sources satisfy, at every point
 * of the search:
 *  - the literal of a source is not false;
 *  - the internal atoms of a source have sources themselves, and following sources never leads
 *    back to an atom (the sources form an acyclic support graph).
 *
 * An atom with a source is therefore founded under the current assignment. When the literal of
 * a source becomes false, its head loses the source, and so do, transitively, the atoms whose
 * sources rely on it ([loseSource]); they go to a to-do list. Backtracking changes nothing:
 * values only become undefined, which keeps the invariant. [check] runs at the propagation
 * fixpoint and only looks at the atoms on the to-do list. It first gives sources back to those
 * it can; the rest is an unfounded set. From it, it takes one smaller unfounded set, grown from a
 * single atom as clasp does, which has fewer external supports and so a shorter loop nogood.
 *
 * @param atomLits the literal of each local atom
 * @param entryLit the literal of each entry
 * @param entryHead the local atom each entry derives
 * @param entryInternal the internal atoms of each entry, without duplicates
 */
internal class LoopComponent(
    private val atomLits: IntArray,
    private val entryLit: IntArray,
    private val entryHead: IntArray,
    private val entryInternal: Array<IntArray>,
) {
    /** The result of [check]. */
    sealed interface Result {
        /** Every atom that is not false has a source: there is no unfounded set. */
        data object Founded : Result

        /** The atoms of an unfounded set were made false; the solver must propagate again. */
        data object Implied : Result

        /** A true atom of an unfounded set: [nogood] is its loop nogood, falsified by the assignment. */
        class Conflict(val nogood: IntArray) : Result
    }

    private val size = atomLits.size
    private val headEntries: Array<IntArray> = groupBy(size, entryHead.indices.map { entryHead[it] to it })
    private val internalOccurrences: Array<IntArray> =
        groupBy(size, entryInternal.indices.flatMap { e -> entryInternal[e].map { it to e } })

    private val source = IntArray(size) { NO_SOURCE }
    private val todo = IntList(size).also { list -> repeat(size) { list.add(it) } }
    private val inTodo = BooleanArray(size) { true }

    // Scratch space of [check]: stamps mark the atoms being sourced (candidate) and the atoms of
    // the unfounded set (inSet) of the current call, so that nothing needs clearing.
    private var stamp = 0
    private val candidate = IntArray(size)
    private val inSet = IntArray(size)
    private val remaining = IntArray(entryLit.size)
    private val stack = IntList()
    private val queue = IntList()

    /**
     * The propagators to register with the solver: one per variable of an entry literal, which
     * takes sources away when the variable makes an entry literal false.
     */
    fun propagators(): List<Pair<Int, Propagator>> =
        entryLit.indices.groupBy { varOf(entryLit[it]) }.map { (v, es) ->
            val entries = es.toIntArray()
            v to Propagator { solver ->
                for (e in entries) {
                    if (source[entryHead[e]] == e && solver.isFalse(entryLit[e])) loseSource(entryHead[e])
                }
                null
            }
        }

    /** Takes the source of [atom] away, and transitively the sources that rely on it. */
    private fun loseSource(atom: Int) {
        stack.add(atom)
        while (!stack.isEmpty()) {
            val a = stack.removeLast()
            if (source[a] == NO_SOURCE) continue
            source[a] = NO_SOURCE
            if (!inTodo[a]) {
                inTodo[a] = true
                todo.add(a)
            }
            for (e in internalOccurrences[a]) if (source[entryHead[e]] == e) stack.add(entryHead[e])
        }
    }

    private fun setSource(atom: Int, entry: Int) {
        source[atom] = entry
        queue.add(atom)
    }

    /**
     * Gives sources to the atoms on the to-do list that can have one again, and handles an
     * unfounded set among the others: if one of its atoms is true, its loop nogood is a conflict;
     * otherwise its atoms are made false, with their external supports (all false) as the reason.
     */
    fun check(solver: SatSolver): Result {
        if (todo.isEmpty()) return Result.Founded
        val s = ++stamp
        // The atoms to source: those on the list without a source that are not false. False atoms
        // stay on the list until backtracking makes them undefined again.
        var kept = 0
        var any = false
        for (i in 0 until todo.size) {
            val a = todo[i]
            if (source[a] != NO_SOURCE) {
                inTodo[a] = false
                continue
            }
            todo[kept++] = a
            if (!solver.isFalse(atomLits[a])) {
                candidate[a] = s
                any = true
            }
        }
        todo.shrinkTo(kept)
        if (!any) return Result.Founded
        solver.counters.unfoundedChecks++

        // An entry can be a source once its literal is not false and its internal atoms all have
        // sources: count the internal atoms without one, then propagate sources as counts drop to 0.
        for (i in 0 until todo.size) {
            val a = todo[i]
            if (candidate[a] != s) continue
            for (e in headEntries[a]) {
                if (solver.isFalse(entryLit[e])) {
                    remaining[e] = -1
                    continue
                }
                var count = 0
                for (x in entryInternal[e]) if (source[x] == NO_SOURCE) count++
                remaining[e] = count
            }
        }
        for (i in 0 until todo.size) {
            val a = todo[i]
            if (candidate[a] != s || source[a] != NO_SOURCE) continue
            for (e in headEntries[a]) {
                if (remaining[e] == 0) {
                    setSource(a, e)
                    break
                }
            }
        }
        while (!queue.isEmpty()) {
            val a = queue.removeLast()
            for (e in internalOccurrences[a]) {
                val h = entryHead[e]
                if (candidate[h] != s || source[h] != NO_SOURCE || remaining[e] <= 0) continue
                if (--remaining[e] == 0) setSource(h, e)
            }
        }

        // The candidates left without a source form the greatest unfounded set; start a smaller
        // one at a true atom if there is one (that gives a conflict), else at any of them. The
        // lowest such atom: the result then depends on the assignment only, not on the order in
        // which sources were lost.
        var start = -1
        var startTrue = false
        for (i in 0 until todo.size) {
            val a = todo[i]
            if (candidate[a] != s || source[a] != NO_SOURCE) continue
            val isTrue = solver.isTrue(atomLits[a])
            if (start < 0 || (isTrue && !startTrue) || (isTrue == startTrue && a < start)) {
                start = a
                startTrue = isTrue
            }
        }
        if (start < 0) return Result.Founded
        val set = unfoundedSet(solver, start, s)
        val ext = externalSupports(set)
        for (k in 0 until set.size) {
            val a = set[k]
            if (solver.isTrue(atomLits[a])) return Result.Conflict(intArrayOf(negate(atomLits[a])) + ext)
        }
        for (k in 0 until set.size) solver.imply(negate(atomLits[set[k]]), ext)
        return Result.Implied
    }

    /**
     * An unfounded set containing [start], within the candidates without a source: every entry of
     * an atom of the set whose literal is not false gets one of its internal atoms (which has no
     * source either) added to the set, unless it already has one in the set.
     */
    private fun unfoundedSet(solver: SatSolver, start: Int, s: Int): IntList {
        val set = IntList()
        inSet[start] = s
        set.add(start)
        var i = 0
        while (i < set.size) {
            val b = set[i++]
            for (e in headEntries[b]) {
                if (solver.isFalse(entryLit[e])) continue
                val internal = entryInternal[e]
                if (internal.any { inSet[it] == s }) continue
                // Not founded, so an internal atom has no source; it is a candidate, since a false one
                // would have made the entry literal false at the fixpoint.
                val x = internal.firstOrNull { candidate[it] == s && source[it] == NO_SOURCE }
                    ?: error("unfounded-set check: an entry of an unfounded atom is neither false nor unfounded")
                inSet[x] = s
                set.add(x)
            }
        }
        return set
    }

    /** The literals of the entries of [set]'s atoms that have no internal atom in [set]. */
    private fun externalSupports(set: IntList): IntArray {
        val s = stamp
        val out = IntList()
        for (k in 0 until set.size) {
            for (e in headEntries[set[k]]) {
                if (entryInternal[e].none { inSet[it] == s }) out.add(entryLit[e])
            }
        }
        return out.toIntArray()
    }

    private companion object {
        /** For each key in 0 until [size], the values of the pairs with that key, in order. */
        fun groupBy(size: Int, pairs: List<Pair<Int, Int>>): Array<IntArray> {
            val lists = Array(size) { IntList(2) }
            for ((k, v) in pairs) lists[k].add(v)
            return Array(size) { lists[it].toIntArray() }
        }
    }
}
