package io.kasp.ground

import arrow.core.raise.Raise
import io.kasp.KaspError
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomPosition
import io.kasp.syntax.Signature
import io.kasp.syntax.Statement
import io.kasp.syntax.atoms

/**
 * Grounds one program after the other, of which each is usually the last one and more, as in a session. If all
 * that a program adds to the last one defines only predicates that the last one mentions nowhere (constraints
 * define none), only the additions are grounded, by the grounder that has the last program in its tables.
 * Otherwise the grounder starts over.
 *
 * Nothing in the last program depends on the additions then: grounding both together would ground the last
 * program first, just as it was, and what the grounder made of it stays right (that an atom is a fact or
 * cannot be derived, that an aggregate has all its elements, that an external atom is defined by no rule).
 * The predicates of facts count as mentioned, and `#external p.` defines `p`.
 *
 * The programs must be [CoreProgram.assignable]: the value of an external atom would become part of the tables,
 * and the rules of an addition must not see it.
 */
internal class KeptGrounder(private val parallelism: GroundParallelism) {
    /** Raises errors in the scope of the call under way: the grounder outlives the call it was made in. */
    private class Scope(var raise: Raise<KaspError>) : Raise<KaspError> {
        override fun raise(r: KaspError): Nothing = raise.raise(r)
    }

    private class Kept(val grounder: Grounder, val scope: Scope, val statements: List<Statement>, val facts: Set<Atom>, val mentioned: Set<Signature>)

    /** The last grounding: compared with the program to ground as it is, so it need not be one that the caller uses. */
    private var kept: Kept? = null

    /** How often only the additions were grounded. */
    var extensions: Int = 0
        private set

    context(raise: Raise<KaspError>)
    fun ground(program: CoreProgram, facts: Set<Atom>): GroundProgram = extended(program, facts) ?: run {
        require(program.assignable) { "the values of external atoms must not be part of a program that grows" }
        val scope = Scope(raise)
        val grounder = Grounder(scope, null, parallelism)
        grounder.run(program, facts).also { kept = Kept(grounder, scope, program.statements, facts, mentioned(program.statements, facts)) }
    }

    /** The ground program if the grounder can go on. Otherwise `null`, and the last grounding is no longer held. */
    context(raise: Raise<KaspError>)
    private fun extended(program: CoreProgram, facts: Set<Atom>): GroundProgram? {
        val last = kept ?: return null
        // Not kept while it grounds: an error, or running out of memory, leaves its tables half changed.
        kept = null
        val statements = added(last.statements, program.statements) ?: return null
        val newFacts = facts.filterNot(last.facts::contains)
        if (facts.size - newFacts.size < last.facts.size || defined(statements, newFacts).any(last.mentioned::contains)) return null
        extensions++
        last.scope.raise = raise
        return last.grounder.run(CoreProgram(statements, program.ownBodies, program.assignable), newFacts).also {
            kept = Kept(last.grounder, last.scope, program.statements, facts, last.mentioned + mentioned(statements, newFacts))
        }
    }

    /** [next] without [last]; `null` unless it has all of [last], in the same order. What is there twice is new once. */
    private fun added(last: List<Statement>, next: List<Statement>): List<Statement>? {
        var matched = 0
        val rest = next.filterNot { st -> (matched < last.size && st == last[matched]).also { if (it) matched++ } }
        return rest.takeIf { matched == last.size }
    }

    private fun defined(statements: List<Statement>, facts: Collection<Atom>): Set<Signature> =
        statements.flatMap { st -> st.atoms().filter { it.second == AtomPosition.HEAD }.map { it.first.signature } }.toSet() + facts.map { it.signature }

    private fun mentioned(statements: List<Statement>, facts: Collection<Atom>): Set<Signature> =
        statements.flatMapTo(HashSet()) { st -> st.atoms().map { it.first.signature } } + facts.map { it.signature }
}
