package io.kasp.ground

import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.Literal
import io.kasp.syntax.Rule
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.elementVariables
import io.kasp.syntax.guardVariables
import io.kasp.syntax.mapTerms
import io.kasp.syntax.variables

/**
 * The scopes of variables. The global variables of a rule are those that occur outside
 * elements: in an atom of its head (unless the head is a choice), a literal of its body that is not
 * an aggregate, the weight, level or terms of a weak constraint, or the bounds of a choice or aggregate, in head or body. They are the same variable
 * everywhere in the rule. Any other variable is local to each element of a choice or aggregate it
 * occurs in, with the element's condition: `Y` is two variables in
 * `{p(Y) : q(Y)} :- #count{Y : r(Y)} >= 1.` (issue #31). These are gringo's scopes, except that gringo
 * moves the condition of the only element of a choice without bounds to the body first, so that
 * its variables are global there (in this rule, but not with a bound that always holds, `0 {...}`).
 *
 * The grounder plans each element on its own, so variables with one name in several elements of a
 * choice, or in several aggregates, do not meet. But an element of a choice does not stay in the head:
 * its condition becomes part of a body (`{p} :- B, c.`, see [Grounder]), where its variables are
 * global. So those that are also local to aggregates of the body get another name in the aggregates.
 */
internal object LocalVariables {

    /** A statement whose local variables are renamed apart, and the original name of each new one. */
    class Scoped(val statement: Statement, private val original: Map<String, String>) {
        fun originalNames(variables: Set<String>): Set<String> = variables.mapTo(LinkedHashSet()) { original[it] ?: it }
    }

    fun renameApart(statement: Statement): Scoped {
        val unchanged = Scoped(statement, emptyMap())
        val rule = statement as? Rule ?: return unchanged
        val head = rule.head as? Choice ?: return unchanged
        val inAggregates = rule.body.filterIsInstance<AggregateLiteral>().flatMapTo(HashSet()) { it.aggregate.elementVariables() }
        if (inAggregates.isEmpty()) return unchanged
        val inChoice = head.elements.flatMapTo(HashSet()) { e -> e.atom.variables() + e.condition.flatMap { it.variables() } }
        val shared = inChoice intersect inAggregates - globals(head, rule.body)
        if (shared.isEmpty()) return unchanged

        // ASP text has no '#' in a variable; a program built from objects may.
        // Each new name is also taken for the ones that follow: `Y` and `Y#` must not both become `Y##`.
        val names = HashSet(inChoice + rule.body.flatMap { it.variables() })
        val renamed = shared.associateWith { name -> generateSequence("$name#") { "$it#" }.first(names::add) }
        fun rename(t: Term): Term = if (t is Term.Var) Term.Var(renamed[t.name] ?: t.name) else t
        // The bounds of the aggregates have global variables only, which are not renamed.
        val body = rule.body.map { if (it is AggregateLiteral) it.mapTerms(::rename) else it }
        return Scoped(Rule(head, body), renamed.entries.associate { (name, new) -> new to name })
    }

    private fun globals(head: Choice, body: List<Literal>): Set<String> = buildSet {
        listOfNotNull(head.lower, head.upper).forEach { addAll(it.term.variables()) }
        body.forEach { addAll(if (it is AggregateLiteral) it.aggregate.guardVariables() else it.variables()) }
    }
}
