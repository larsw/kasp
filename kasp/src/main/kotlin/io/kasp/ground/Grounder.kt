package io.kasp.ground

import arrow.core.Either
import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.context.bind
import arrow.core.raise.context.ensure
import arrow.core.raise.context.raise
import arrow.core.raise.context.withError
import arrow.core.raise.either
import arrow.core.raise.mapOrAccumulate
import io.kasp.KaspError
import io.kasp.plus
import io.kasp.syntax.AggFunction
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.ChoiceElement
import io.kasp.syntax.CmpOp
import io.kasp.syntax.externalValue
import io.kasp.syntax.isExternalMarker
import io.kasp.syntax.Comparison
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Head
import io.kasp.syntax.Literal
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Signature
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.TermOrder
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.cartesian
import io.kasp.syntax.collectBindable
import io.kasp.syntax.collectVariables
import io.kasp.syntax.elementVariables
import io.kasp.syntax.guardVariables
import io.kasp.syntax.hasInterval
import io.kasp.syntax.mapTerms
import io.kasp.syntax.variables
import io.kasp.util.IntList
import java.math.BigInteger
import java.util.BitSet
import java.util.IdentityHashMap
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.atomic.AtomicLong

/** Upper bound on the number of candidate values of a #sum assignment like `N = #sum{...}`. */
private const val MAX_AGGREGATE_VALUES = 100_000

/**
 * Upper bound on the number of candidate values of a #count, #min or #max assignment. They have
 * at most one more value than elements, and each value has a ground rule with all the elements:
 * at this bound 10^8 elements, more than a grounding holds in memory (`N = #count{ X : p(X) }`
 * over 10,000 guessed atoms runs out of a 16 GB heap). A recursive assignment whose values grow
 * by one in every round of its component, as in `{ r(X) } :- X = #count{ A : r(A) }.` (on which
 * gringo does not stop either), ends here after some seconds instead of never.
 */
private const val MAX_EXTREME_VALUES = 10_000

/**
 * The elements that recursive aggregates may ground to drop instances while a component is
 * grounded (see [Grounder.prunesDeferred]); beyond that they are left out again. Their elements are
 * then grounded once per instance in each round, which, where the values of an assignment grow
 * without end, would make the rounds slower and slower before [MAX_EXTREME_VALUES] is reached.
 */
private const val PRUNING_BUDGET = 10_000_000L

/**
 * The work that the grounding for the external atoms may do (see [Grounder.ExternalDecisions]), in
 * candidates visited by a join, and what the other steps count as, roughly by the time and the memory
 * they take. All of it on instances is half a million of them, with one head atom each.
 */
private const val DEFINITIONS_BUDGET = 100_000_000L
private const val WORK_PER_HEAD = 200L
private const val WORK_PER_ELEMENT = 100L
private const val WORK_PER_VALUE = 5L
private const val MAX_DEFINITION_TERM_DEPTH = 512

/** For each element of an aggregate in a ground rule: the rules for the values of an assignment share the elements. */
private const val WORK_PER_SHARED_ELEMENT = 3L

/**
 * The size of the memo of aggregate evaluations of the elements of a choice rule in one round (see
 * [Grounder.memoized]): one for each evaluation, plus the elements of the ground aggregates in it.
 */
private const val AGG_MEMO_WEIGHT = 1 shl 14

/** The cost of simplifying a ground rule in the end, in candidates visited by a join (see [GroundParallelism]). */
private const val WORK_PER_RULE = 50L

/**
 * The words that a ground rule takes in memory, about, with its entry in a set and empty lists (see
 * [GroundParallelism.partBudget]); and those for each atom of it, for each aggregate, and for each
 * element of an aggregate (a list of terms and two of atoms) besides its atoms and terms.
 */
private const val WORDS_PER_RULE = 32
private const val WORDS_PER_ATOM = 3
private const val WORDS_PER_AGGREGATE = 16
private const val WORDS_PER_ELEMENT = 16

/** A part ends after the last complete chunk of its candidates, of which it has about this many. */
private const val CHUNKS_PER_PART = 8

/** Parts of a split rule look at their batch after this many candidates of a match, or values of an interval or aggregate (a power of 2). */
private const val STOP_CHECK = 4096

/** A later match is split instead if a candidate of this one is more work than this many parts. */
private const val DEEPER_SPLIT = 4

/** A split goes on while the other threads take at least this many times the time this thread takes for their results. */
private const val MIN_OTHER_SHARE = 1.0

/** A rule with a head is split only if its join visits at least this many candidates for each instance. */
private const val MIN_VISITS_PER_INSTANCE = 4

/**
 * On how many threads a program is grounded, and which rules are worth dividing between them; see
 * docs/parallel-grounding.md. Work is counted in candidates visited by a join.
 */
internal class GroundParallelism(
    val threads: Int = 1,
    /** A rule (or a match in it) is split if its join is estimated to do at least this much work. */
    val minWork: Long = 200_000,
    /** The work aimed at for each part. */
    val partWork: Long = 50_000,
    /**
     * The most that a part holds, in words: a reference or a number for each variable and atom of
     * an instance of a rule with a head; for a ground rule, [WORDS_PER_RULE] and a few for each of its
     * atoms and aggregate elements (see [words]).
     */
    val partBudget: Int = 1 shl 16,
    /**
     * The most that all parts computed ahead hold together, in words, whatever the number of threads
     * (16 MB by default). A part that would go beyond it ends early, like one beyond [partBudget].
     */
    val budget: Long = 1L shl 21,
    /**
     * Whether a split backs off: the rule is grounded on this thread from then on if a first part,
     * grounded here, shows that its join yields an instance for nearly every candidate; after two
     * parts per thread, if the parts so far show that, or taking their results took this thread
     * longer than the other threads took for them; or if a part fails. Parts too large to hold are
     * followed by smaller ones. Otherwise a split goes on to the end unless a part fails.
     */
    val adaptive: Boolean = true,
    /** The stack size of the other threads, in bytes; 0 for the JVM's default (see `-Xss`). */
    val stackSize: Long = 0,
) {
    /** The matches split so far. */
    var splits: Int = 0

    /** The parts that ended early, whose other candidates the calling thread grounded. */
    var incompleteParts: Int = 0

    /** Of these, the parts that ended with an error (also a stack overflow). */
    var failedParts: Int = 0
}

/** The words that [rule] takes in memory, about (see [WORDS_PER_RULE]). */
private fun words(rule: GRule): Int = WORDS_PER_RULE + WORDS_PER_ATOM * rule.head.size + words(rule.body)

private fun words(weak: GWeak): Int = WORDS_PER_RULE + weak.key.size + words(weak.body)

private fun words(body: GBody): Int {
    var n = WORDS_PER_ATOM * (body.pos.size + body.neg.size)
    for (literal in body.aggs) {
        n += WORDS_PER_AGGREGATE
        for (e in literal.aggregate.elements) n += WORDS_PER_ELEMENT + e.tuple.size + WORDS_PER_ATOM * (e.pos.size + e.neg.size)
    }
    return n
}

/**
 * Bottom-up grounder.
 *
 * Predicates are processed component by component (strongly connected components of the
 * predicate dependency graph, dependencies first). Inside a component rules are instantiated
 * semi-naively against the set of *possible* atoms. Atoms derived by rules whose body is
 * already known to be true are *certain* (facts), so stratified programs are fully evaluated
 * here and the solver only sees the genuinely non-deterministic part.
 *
 * The evaluation plan of a rule is compiled before it runs: the rule's variables are numbered
 * and bound in an array, each match knows which arguments are bound (its index and key), and
 * terms are compiled to small objects over the array (see [Ev]).
 */
internal class Grounder private constructor(
    private val raise: Raise<KaspError>,
    /** The grounder that this one works for on another thread, if any (see [Split]). */
    private val parent: Grounder?,
    private val parallelism: GroundParallelism,
    /**
     * Whether this grounder only finds out which external atoms the rules define (see
     * [ExternalDecisions]): it keeps the instances that kasp prunes although gringo would not.
     */
    private val definitions: Boolean = false,
) {

    companion object {
        /** The ground program does not depend on [parallelism]. */
        context(raise: Raise<KaspError>)
        fun ground(
            program: Program,
            facts: Collection<Atom>,
            parallelism: GroundParallelism = GroundParallelism(),
        ): GroundProgram = Grounder(raise, null, parallelism).run(program, facts)
    }

    // ---- atom table --------------------------------------------------------------------------
    // Shared by the grounders of a run. Those on other threads only read it, and only the parts that
    // do not change meanwhile (see [Split]).
    private val atomIds: HashMap<Atom, Int> = parent?.atomIds ?: HashMap()
    private val atomList: ArrayList<Atom> = parent?.atomList ?: ArrayList()
    private val certain: BitSet = parent?.certain ?: BitSet()
    private val possible: BitSet = parent?.possible ?: BitSet()
    private val relations: HashMap<Signature, Relation> = parent?.relations ?: HashMap()

    /** Head signatures whose extension is not final yet. */
    private val pending: HashSet<Signature> = parent?.pending ?: HashSet()

    // ---- output ------------------------------------------------------------------------------
    // Sets, in the order of derivation; on another thread, lists for one part of a rule's instances.
    private var groundRules: MutableCollection<GRule> = LinkedHashSet()

    /** An `#external` declaration: its position among the declarations of the program, and its value. */
    private data class External(val order: Int, val value: String)

    /** An instance of an `#external` declaration: the atom it selects if its ground [conditions] may hold. */
    private class ExternalInstance(val atom: Int, val declaration: External, val conditions: GBody)

    /**
     * The atoms that a grounder with [definitions] found to be external, with their values (`true`,
     * `free` or `false`).
     *
     * Which atoms are external depends on which ground rules there are. This grounder prunes more
     * instances than gringo does, so if it decided that from its own rules, an atom would keep or
     * lose its external value depending on what is pruned (issue #29). Therefore, if an aggregate
     * takes part, the rules that the external atoms depend on are grounded twice: first only to
     * decide which atoms are external, with the README's rule for when an aggregate is false in place
     * of the pruning, and then for the solver, with these atoms in the domain.
     *
     * The instances that are kept only for this may be many more than the solver's, or have no end (like
     * `p(X+1) :- p(X).`, if only a pruned instance gives a first p(X), or `p(X) :- X = #count{ Y : p(Y) } < 2.`,
     * on which gringo does not stop either). So the first grounding has a budget for all of its work
     * ([DEFINITIONS_BUDGET]). If it exceeds that or any other limit, it is given up, and which atoms are
     * external is decided from the solver's ground program, by the same rule: the pruned instances
     * then define nothing. An error of the first grounding is never reported: the solver's grounding
     * reports it, if it has the same.
     *
     * The rule: an aggregate is false if no value between the least and the greatest one it can
     * take (see [AggRange]) satisfies its guards. The guards of `s = #agg{...} op t` count one by
     * one, as if they were two aggregates (see [AggregateGuards.twice]). So in
     * `a :- 1 = #count{1 : b; 2 : b} > 1.` the rule defines `a`, although its body never holds.
     */
    private class ExternalDecisions(val values: Map<Atom, String>)

    /** The decisions made beforehand, if an aggregate takes part in them and the budget was enough. */
    private var decisions: Option<ExternalDecisions> = None

    /** The predicates that the external atoms with a value other than `false` depend on (see [externalCone]). */
    private var cone: Set<Signature> = emptySet()

    /**
     * The instances of the `#external` declarations; the values are given once the program is
     * grounded, since a rule may still define the atom (see [decideExternals]).
     */
    private val externals = ArrayList<ExternalInstance>()
    private var groundWeak: MutableCollection<GWeak> = LinkedHashSet()
    private var inconsistent = false

    // ---- per-instantiation state -------------------------------------------------------------
    private var delta: Map<Signature, IntRange> = emptyMap()
    private val aggResults = HashMap<Int, AggResult>()

    /** Evaluations of the body aggregates of a choice rule whose elements are instantiated for new atoms (see [memoized]). */
    private val aggMemo = HashMap<Any, Any>()

    /** The [memoWeight] of the evaluations in [aggMemo], at most [AGG_MEMO_WEIGHT]. */
    private var aggMemoWeight = 0L

    /** The last evaluation of each of these aggregates (by owner), with its key (see [memoized]). */
    private val aggLast = HashMap<Int, LastEvaluation>()

    private class LastEvaluation(var key: Any, var value: Any)

    /**
     * While a component is grounded, rules with recursive aggregates only make their head atoms
     * possible (their aggregates are left out); their ground rules are emitted once the component
     * is complete. See [groundComponent].
     */
    private var possibleOnly = false

    /**
     * While [possibleOnly] instantiates a rule that is instantiated in full whenever an atom it
     * mentions is added (one whose recursive aggregate assigns a variable): its other recursive
     * aggregates are then not left out, but drop the instances in which no value they can take
     * with the elements found so far satisfies their comparison (see [mayHold]), and so do its
     * aggregates that are not recursive, which [decide] keeps unless all their elements are
     * certain. Without that, a value assigned to the variable could make a head atom possible that
     * adds an element, which adds a value, and so on without end
     * (`{ r(X) } :- X = #count{ A : r(A) }, #min{ 0 : r(0); 5 } = X.`).
     *
     * Such a rule is also probed and emitted with this set, once the component is complete: its
     * instances must not make an atom possible that the instances above did not, or the ground
     * dependency graph misses the edges of the rules that mention it, and an aggregate that is
     * recursive through it is not encoded. (Emitted without pruning,
     * `r(X) :- X = #sum{ A : r(A) }, #min{ 3 : not r(0) } <= X.` gave `r(0) :- #min{3:not r(0)}<=0.`,
     * whose aggregate cannot hold, after the probes, and with it an unfounded r(0) in another rule.)
     * The elements at the end are those found last, with at least as many of them certain, so an
     * instance dropped above is dropped here too.
     */
    private var prunesDeferred = false

    /** The elements grounded for [prunesDeferred] in the current component, up to [PRUNING_BUDGET]. */
    private var pruningWork = 0L

    /**
     * While the rules of a component with recursive aggregates are probed, instances only record
     * the dependencies between their ground atoms (see [groundComponent]).
     */
    private var probing = false

    /** The ground rules added while the current component is grounded, if they are logged (see [groundComponent]). */
    private var componentRules: ArrayList<GRule>? = null

    /** Positive dependencies between the ground atoms of the current component's rules: head to body atoms. */
    private var dependencies: HashMap<Int, IntList>? = null

    /**
     * The strongly connected component of each atom in the [dependencies] of the component being
     * grounded, while its probed rules are emitted: an aggregate is recursive in a ground rule iff
     * one of the positive atoms of its elements is in the component of a head atom. Only the graph
     * of its own component has all the dependencies of an atom, so this is never used for another.
     */
    private var groundComponents: Map<Int, Int> = emptyMap()

    /** The head atoms of the instance being emitted, while [groundComponents] is in use. */
    private var instanceHeads: List<Int> = emptyList()

    /** Encodes positive recursive aggregates as rules; see [RecursiveAggregates]. */
    private val recursiveAggregates = RecursiveAggregates(
        atom = { a -> addPossible(a) },
        rule = { r -> addRule(r) },
        raise = raise,
    )

    /**
     * Adds a ground rule (in a part, charging it), and logs it while a component's rules are logged.
     */
    private fun addRule(r: GRule) {
        if (definitions) for (a in r.body.aggs) spend(WORK_PER_SHARED_ELEMENT * a.aggregate.elements.size)
        componentRules?.add(r)
        if (groundRules.add(r) && memory != null) charge(words(r).toLong())
    }

    private fun addWeak(w: GWeak) {
        if (groundWeak.add(w) && memory != null) charge(words(w).toLong())
    }

    private fun intern(atom: Atom): Int = atomIds.getOrPut(atom) {
        if (parent != null) throw AssertionError("$atom is new to a thread that must not change the atom table")
        atomList += atom
        atomList.size - 1
    }

    private fun addPossible(atom: Atom): Int {
        if (definitions && atom.args.any(::definitionTermIsTooDeep)) {
            raise.raise(KaspError.GroundingError("too much work to decide which atoms are external"))
        }
        val id = intern(atom)
        if (!possible[id]) {
            possible.set(id)
            relations.getOrPut(atom.signature) { Relation(atom.args.size) }.add(atom, id)
        }
        return id
    }

    /** Checks nested function terms before they reach a recursively-hashed atom in the definition pass. */
    private fun definitionTermIsTooDeep(term: Term): Boolean {
        if (term !is Term.Fn) return false
        val todo = ArrayDeque<Pair<Term, Int>>()
        todo.addLast(term to 1)
        while (todo.isNotEmpty()) {
            val (current, depth) = todo.removeLast()
            if (depth > MAX_DEFINITION_TERM_DEPTH) return true
            if (current is Term.Fn) current.args.forEach { arg ->
                if (arg is Term.Fn) todo.addLast(arg to depth + 1)
            }
        }
        return false
    }

    private fun isComplete(sig: Signature): Boolean = sig !in pending

    // ==========================================================================================
    // Driver
    // ==========================================================================================

    private fun run(program: Program, facts: Collection<Atom>): GroundProgram = withTasks { groundAll(program, facts) }

    /** Runs [block] with the other threads, if there are any. */
    private fun <T> withTasks(block: () -> T): T {
        if (parallelism.threads == 1) return block()
        return OrderedTasks(parallelism.threads, parallelism.stackSize).use { tasks ->
            this.tasks = tasks
            block()
        }
    }

    private fun groundAll(program: Program, facts: Collection<Atom>): GroundProgram {
        for (f in facts) certain.set(addPossible(f))

        val statements = program.statements.filter { it !is ShowDirective }
        val infos = compileAll(statements)
        val (defining, checking) = infos.partition { (it.statement as? Rule)?.head != null }
        cone = externalCone(defining)
        val inCone = defining.filter { r -> r.headSignatures.any { it in cone } }
        if (inCone.any { r -> r.body.any { it is AggregateLiteral } }) {
            val relevant = statements.filterIndexed { i, _ -> infos[i].headSignatures.any { it in cone } }
            decisions = decideBeforehand(relevant, facts.filter { it.signature in cone }, cone)
        }
        decisions.fold({ groundDefining(defining) }) { decided ->
            decided.values.keys.forEach { addPossible(it) }
            groundDefining(defining.filter { it.external.isNone() })
        }
        for (info in checking) instantiate(info, -1)

        return finish(program.statements.filterIsInstance<ShowDirective>())
    }

    /**
     * Grounds the [rules] (those with heads in [cone]) to decide which atoms are external; none if that
     * fails, for whatever reason (see [ExternalDecisions]). On one thread, so that whether the budget is
     * enough does not depend on their number; the budget also limits the time this takes.
     */
    private fun decideBeforehand(rules: List<Statement>, facts: Collection<Atom>, cone: Set<Signature>): Option<ExternalDecisions> =
        either<KaspError, ExternalDecisions> { Grounder(this, null, GroundParallelism(), definitions = true).runDefinitions(rules, facts, cone) }.getOrNone()

    private fun runDefinitions(rules: List<Statement>, facts: Collection<Atom>, cone: Set<Signature>): ExternalDecisions {
        this.cone = cone
        for (f in facts) certain.set(addPossible(f))
        groundDefining(compileAll(rules))
        return ExternalDecisions(decideExternals().mapKeys { (id, _) -> atomList[id] })
    }

    /** The work done with [definitions] (see [DEFINITIONS_BUDGET]). */
    private var work = 0L

    /** With [definitions], counts [amount] as work done, or about to be done, and ends the grounding if that is too much. */
    private fun spend(amount: Long) {
        if (!definitions) return
        work = saturatedSum(work, amount)
        if (work > DEFINITIONS_BUDGET) raise.raise(KaspError.GroundingError("too much work to decide which atoms are external"))
    }

    /**
     * The predicates that matter for which atoms are external: those that the external atoms with a
     * value other than `false` depend on (in a rule or declaration), with those of the other atoms in
     * the heads of these rules. Empty if every external atom is false, defined by a rule or not.
     */
    private fun externalCone(defining: List<RuleInfo>): Set<Signature> {
        val rulesOf = HashMap<Signature, MutableList<RuleInfo>>()
        for (r in defining) for (h in r.headSignatures) rulesOf.getOrPut(h) { ArrayList() } += r
        val cone = HashSet<Signature>()
        val todo = ArrayDeque<Signature>()
        fun add(signatures: Set<Signature>) = signatures.forEach { if (cone.add(it)) todo += it }
        for (r in defining) if (r.external.isSome { it.value == "true" || it.value == "free" }) add(r.headSignatures)
        while (todo.isNotEmpty()) {
            for (r in rulesOf[todo.removeFirst()].orEmpty()) {
                add(r.headSignatures)
                add(r.bodySignatures)
            }
        }
        return cone
    }

    /** Grounds the rules with heads, component by component. */
    private fun groundDefining(defining: List<RuleInfo>) {
        defining.filter { it.external.isSome() }.forEachIndexed { i, info -> info.external = info.external.map { it.copy(order = i) } }
        val components = dependencyOrder(defining)
        defining.forEach { pending += it.headSignatures }

        for (component in components) {
            val rules = defining.mapNotNull { definingPart(it, component) }
            for (r in rules.flatMap { listOf(it) + it.elements }) {
                // New atoms of the body of a choice rule are left to the choice rule (see [groundComponent]).
                r.recursive = r.body.indices.drop(r.conditionStart.getOrElse { 0 }).filter { i ->
                    val l = r.body[i]
                    l is AtomLiteral && !l.negated && l.atom.signature in component
                }
                markRecursiveAggregates(r, component)
            }
            groundComponent(component, rules)
            pending -= component
        }
    }

    /**
     * Grounds the rules of a component semi-naively. A rule with recursive aggregates (whose
     * elements depend on the component) cannot be grounded before the component is complete: until
     * then its instances only make their head atoms possible, ignoring the recursive aggregates.
     * Such a rule is instantiated semi-naively too (an instance with no new atom in its body adds
     * no head atom), unless a recursive aggregate may assign a variable: the candidate values of an
     * assignment depend on all the elements found so far, so the rule is instantiated in full
     * whenever an atom it depends on is added (the last time with the final elements). The head
     * atoms made possible must be all those that the rules emitted at the end have, or the ground
     * dependency graph below misses the edges of the rules that mention the others.
     *
     * A choice rule instantiated in full, or for new atoms of its body, has all the elements whose
     * conditions hold so far: one pass over its body for all of them. A new atom of the condition of
     * an element may add an instance of the element to any instance of the body, also an old one
     * (issue #25). So the elements whose conditions have positive atoms are also rules of their own,
     * `{p} :- B, c.` (see [splitConditions]), and these are instantiated semi-naively for the new atoms
     * of `c`, and for those only: every instance of `B` and `c` is in the first, full instantiation of
     * the choice rule, or has a new atom in `B` (then the choice rule finds it) or in `c` (then the
     * element's rule does) in the round after its last atom was added. A choice rule that is
     * instantiated in full for every new atom it mentions needs no more than that.
     *
     * Once nothing is added any more, these rules are instantiated once more and emitted. If some
     * of their aggregates are positive and may be recursive, an aggregate that is recursive at the
     * level of predicates but not in a ground rule (no positive atom of its elements depends on the
     * rule's head) is an ordinary aggregate there; only the others are encoded (see
     * [RecursiveAggregates]). Which ones they are is read from the ground dependency graph of the
     * component, which must have every positive dependency of the rules emitted for it: a loop
     * through an encoded aggregate may go through any of them. The rules without such aggregates
     * are emitted first, and their edges are taken from the ground rules they add, as for the rules
     * emitted while the component was grounded. Only the rules with such aggregates, which cannot
     * be emitted before the graph is known, are probed for their edges first and emitted after.
     *
     * The edges of an emitted rule are those of the rule that the solver gets: if [groundBody]
     * left an atom out of the body (a certain atom, or the elements of an aggregate it found true),
     * or [emit] dropped the rule (a head atom is certain), the solver has no such dependency, so no
     * loop through it. A probe runs the same [groundBody] and records what [emit] would add, so its
     * edges are a superset of those of the rule emitted later: atoms only become certain, and an
     * encoded aggregate depends, through its auxiliary atoms, on the same atoms of its elements.
     * Probing every deferred rule instead would instantiate the others twice.
     *
     * With [definitions], no aggregate is encoded, so there is nothing to probe: the bounds on the atoms
     * are founded on what the elements of an aggregate derive (see [Bounds]).
     */
    private fun groundComponent(component: Set<Signature>, rules: List<RuleInfo>) {
        val (deferred, plain) = rules.partition { it.deferredAggregates.isNotEmpty() }
        val (assigning, seminaive) = deferred.partition { it.mayAssignDeferred() }
        val probes = !definitions && deferred.any { it.positiveRecursiveAggregates.isNotEmpty() }
        if (probes) componentRules = ArrayList()
        fun sizes() = component.associateWith { relations[it]?.size ?: 0 }
        pruningWork = 0
        var previous = sizes()
        delta = emptyMap()
        for (r in plain) instantiate(r, -1)
        for (r in deferred) instantiatePossible(r, -1, inFull = r in assigning)
        while (true) {
            val now = sizes()
            if (now == previous) break
            delta = component.associateWith { (previous[it] ?: 0) until (now[it] ?: 0) }
            fun recursiveDeltas(r: RuleInfo) = r.recursive.filter { i -> !delta.getValue((r.body[i] as AtomLiteral).atom.signature).isEmpty() }
            for (r in plain) {
                for (i in recursiveDeltas(r)) instantiate(r, i)
                forElements(r) { e -> for (i in recursiveDeltas(e)) instantiate(e, i) }
            }
            for (r in seminaive) {
                for (i in recursiveDeltas(r)) instantiatePossible(r, i)
                forElements(r) { e -> for (i in recursiveDeltas(e)) instantiatePossible(e, i) }
            }
            for (r in assigning) if (r.bodySignatures.any { delta[it]?.isEmpty() == false }) instantiatePossible(r, -1, inFull = true)
            previous = now
        }
        delta = emptyMap()
        fun emitAll(rs: List<RuleInfo>) {
            for (r in rs) pruning(r in assigning) { instantiate(r, -1) }
        }
        if (!probes) {
            emitAll(deferred)
            assertNothingNew(component, previous)
            return
        }
        val (probed, unprobed) = deferred.partition { it.positiveRecursiveAggregates.isNotEmpty() }
        emitAll(unprobed)
        val edges = HashMap<Int, IntList>()
        for (r in componentRules.orEmpty()) addDependencies(edges, r.head, r.body)
        componentRules = null
        dependencies = edges
        probing = true
        try {
            emitAll(probed)
        } finally {
            probing = false
        }
        groundComponents = stronglyConnected(edges)
        dependencies = null
        emitAll(probed)
        groundComponents = emptyMap()
        assertNothingNew(component, previous)
    }

    /** Runs [block] for the rule of each element of [r] (see [RuleInfo.elements]); they share the evaluations of its body aggregates (see [memoized]). */
    private inline fun forElements(r: RuleInfo, block: (RuleInfo) -> Unit) {
        if (r.elements.isEmpty()) return
        for (e in r.elements) block(e)
        clearMemo()
    }

    private fun clearMemo() {
        aggMemo.clear()
        aggMemoWeight = 0L
        aggLast.clear()
    }

    /** Runs [block] with [prunesDeferred] set to [on]. */
    private inline fun pruning(on: Boolean, block: () -> Unit) {
        prunesDeferred = on
        try {
            block()
        } finally {
            prunesDeferred = false
        }
    }

    /**
     * Checks (with assertions on, as in the tests) that the rules emitted once the component was
     * complete made no atom of it possible that it did not have at the end of [groundComponent]'s
     * fixpoint, whose [sizes] they were: the ground dependency graph has the edges of those atoms only.
     */
    private fun assertNothingNew(component: Set<Signature>, sizes: Map<Signature, Int>) {
        assert(component.all { (relations[it]?.size ?: 0) == (sizes[it] ?: 0) }) {
            "rules emitted after the fixpoint of ${component.joinToString()} made new atoms possible"
        }
    }

    /** Whether a recursive aggregate of the rule may assign a variable (`X = #count{...}`), depending on the plan. */
    private fun RuleInfo.mayAssignDeferred(): Boolean = deferredAggregates.any { i ->
        assignedVariable(body[i] as AggregateLiteral, emptySet()) != null
    }

    /**
     * Instantiates a rule of the component being grounded, making its head atoms possible; [inFull]
     * if the rule is instantiated in full again whenever an atom it mentions is added (see [prunesDeferred]).
     */
    private fun instantiatePossible(info: RuleInfo, deltaIndex: Int, inFull: Boolean = false) {
        possibleOnly = true
        try {
            pruning(inFull) { instantiate(info, deltaIndex) }
        } finally {
            possibleOnly = false
        }
    }

    /**
     * Adds the positive dependencies of the [heads] on the atoms of [body] and of the elements of its
     * positive aggregates. A negated aggregate is, like a negative literal, true or false in the reduct.
     */
    private fun addDependencies(edges: HashMap<Int, IntList>, heads: List<Int>, body: GBody) {
        if (heads.isEmpty()) return
        val atoms = body.pos + body.aggs.filterNot { it.negated }.flatMap { a -> a.aggregate.elements.flatMap { it.pos } }
        if (atoms.isEmpty()) return
        for (h in heads) {
            val out = edges.getOrPut(h) { IntList() }
            for (a in atoms) out.add(a)
        }
    }

    /** The strongly connected component of each atom of the graph [edges] (iterative Tarjan). */
    private fun stronglyConnected(edges: Map<Int, IntList>): Map<Int, Int> {
        val index = HashMap<Int, Int>()
        val low = HashMap<Int, Int>()
        val component = HashMap<Int, Int>()
        val stack = IntList()
        val onStack = HashSet<Int>()
        var counter = 0
        for (root in edges.keys) {
            if (root in index) continue
            // Frames: the atom and the position of its next successor.
            val work = ArrayDeque<IntArray>()
            fun open(v: Int) {
                index[v] = counter; low[v] = counter; counter++
                stack.add(v); onStack += v
                work.addLast(intArrayOf(v, 0))
            }
            open(root)
            while (work.isNotEmpty()) {
                val frame = work.last()
                val v = frame[0]
                val successors = edges[v]
                if (successors != null && frame[1] < successors.size) {
                    val w = successors[frame[1]++]
                    if (w !in index) open(w) else if (w in onStack) low[v] = minOf(low.getValue(v), index.getValue(w))
                } else {
                    work.removeLast()
                    if (work.isNotEmpty()) {
                        val parent = work.last()[0]
                        low[parent] = minOf(low.getValue(parent), low.getValue(v))
                    }
                    if (low[v] == index[v]) {
                        while (true) {
                            val w = stack.removeLast()
                            onStack -= w
                            component[w] = v
                            if (w == v) break
                        }
                    }
                }
            }
        }
        return component
    }

    /** Topologically sorted strongly connected components (dependencies first), iterative Tarjan. */
    private fun dependencyOrder(rules: List<RuleInfo>): List<Set<Signature>> {
        val edges = LinkedHashMap<Signature, MutableSet<Signature>>()
        for (r in rules.flatMap { it.parts }) for (h in r.headSignatures) {
            edges.getOrPut(h) { LinkedHashSet() } += r.bodySignatures
            // Atoms of one disjunctive/choice head depend on each other's rules only via bodies.
        }
        val nodes = LinkedHashSet<Signature>().apply {
            addAll(edges.keys); edges.values.forEach { addAll(it) }
        }.toList()
        val index = HashMap<Signature, Int>()
        val low = HashMap<Signature, Int>()
        val onStack = HashSet<Signature>()
        val stack = ArrayDeque<Signature>()
        val result = ArrayList<Set<Signature>>()
        var counter = 0

        for (root in nodes) {
            if (root in index) continue
            val work = ArrayDeque<Pair<Signature, Iterator<Signature>>>()
            index[root] = counter; low[root] = counter; counter++
            stack.addLast(root); onStack += root
            work.addLast(root to (edges[root] ?: emptySet()).iterator())
            while (work.isNotEmpty()) {
                (val v = first, val it = second) = work.last()
                if (it.hasNext()) {
                    val w = it.next()
                    if (w !in index) {
                        index[w] = counter; low[w] = counter; counter++
                        stack.addLast(w); onStack += w
                        work.addLast(w to (edges[w] ?: emptySet<Signature>()).iterator())
                    } else if (w in onStack) {
                        low[v] = minOf(low.getValue(v), index.getValue(w))
                    }
                } else {
                    work.removeLast()
                    if (work.isNotEmpty()) {
                        val parent = work.last().first
                        low[parent] = minOf(low.getValue(parent), low.getValue(v))
                    }
                    if (low[v] == index[v]) {
                        val comp = LinkedHashSet<Signature>()
                        while (true) {
                            val w = stack.removeLast()
                            onStack -= w
                            comp += w
                            if (w == v) break
                        }
                        result += comp
                    }
                }
            }
        }
        return result
    }

    /**
     * Finds the aggregates of [r] that are recursive in [component]: those whose elements mention a
     * predicate of the component. They are grounded once the component is complete; a positive
     * aggregate whose elements depend positively on the component takes part in loops and is
     * encoded by rules (see [RecursiveAggregates]).
     */
    private fun markRecursiveAggregates(r: RuleInfo, component: Set<Signature>) {
        val deferred = HashSet<Int>()
        val positive = HashSet<Int>()
        r.body.forEachIndexed { i, l ->
            if (l !is AggregateLiteral) return@forEachIndexed
            val conditions = l.aggregate.elements.flatMap { it.condition }.filterIsInstance<AtomLiteral>()
            if (conditions.any { it.atom.signature in component }) deferred += i
            if (!l.negated && conditions.any { !it.negated && it.atom.signature in component }) positive += i
        }
        r.deferredAggregates = deferred
        r.positiveRecursiveAggregates = positive
    }

    // ==========================================================================================
    // Rule compilation and safety
    // ==========================================================================================

    /** A statement to ground. */
    private inner class RuleInfo(
        val statement: Statement,
        /**
         * The statement in messages: that as written, if [statement] solves it for a variable (see
         * [compileStatement]) or is a part of a choice rule (see [splitConditions]).
         */
        val text: String = statement.toString(),
        /** For the rule of an element of a choice rule, the index in [body] where its condition starts (see [splitConditions]). */
        val conditionStart: Option<Int> = None,
    ) {
        val head: Head? = (statement as? Rule)?.head

        /**
         * The `#external` declaration the rule stands for, if any (its order is set by [run]); its
         * marker is left out of [body].
         */
        var external: Option<External> = (statement as? Rule)?.externalValue()?.map { External(-1, it) } ?: None
        val body: List<Literal> = when (statement) {
            is Rule -> if (external.isSome()) statement.body.filterNot(::isExternalMarker) else statement.body
            is WeakConstraint -> statement.body
            is ShowDirective -> emptyList()
        }
        val headSignatures: Set<Signature> = when (val h = head) {
            is Disjunction -> h.atoms.map { it.signature }.toSet()
            is Choice -> h.elements.map { it.atom.signature }.toSet()
            null -> emptySet()
        }

        val bodySignatures: Set<Signature> = buildSet {
            fun lits(ls: List<Literal>) {
                for (l in ls) when (l) {
                    is AtomLiteral -> add(l.atom.signature)
                    is Comparison -> Unit
                    is AggregateLiteral -> l.aggregate.elements.forEach { lits(it.condition) }
                }
            }
            lits(body)
            if (head is Choice) head.elements.forEach { lits(it.condition) }
        }

        /**
         * Global variables of each aggregate literal (by body index). Those local to the elements of a
         * choice head do not occur in the aggregates (see [LocalVariables]).
         */
        val aggregateGlobals: Map<Int, Set<String>> = buildMap {
            val outside = HashSet<String>()
            head?.let { h ->
                when (h) {
                    is Disjunction -> h.atoms.forEach { outside += it.variables() }
                    is Choice -> h.elements.forEach { e -> outside += e.atom.variables(); e.condition.forEach { outside += it.variables() } }
                }
            }
            if (statement is WeakConstraint) {
                statement.weight.collectVariables(outside)
                statement.level.collectVariables(outside)
                statement.terms.forEach { it.collectVariables(outside) }
            }
            for (l in body) outside += when (l) {
                is AggregateLiteral -> l.aggregate.guardVariables()
                else -> l.variables()
            }
            body.forEachIndexed { i, l ->
                if (l is AggregateLiteral) put(i, (l.aggregate.variables() intersect outside) + l.aggregate.guardVariables())
            }
        }

        /** For a choice rule: its elements whose conditions have positive atoms, as rules of their own (see [splitConditions]). */
        var elements: List<RuleInfo> = emptyList()

        /**
         * The rules that together define what this one does, for the dependency order only (see
         * [dependencyOrder]), each with the dependencies of its own head atoms: its [elements], and first
         * the choice rule of the other elements, if there are any.
         */
        var parts: List<RuleInfo> = listOf(this)

        /**
         * The slots of the global variables of the aggregate at body index [i], by name, if its
         * evaluations are memoized (see [memoized]): in the rule of an element of a choice rule.
         */
        fun memoSlots(i: Int): IntArray? =
            if (conditionStart.isNone()) null else aggregateGlobals.getValue(i).sorted().map(slot).toIntArray()

        val plans = HashMap<Int, List<Step>>()
        var boundByBody: Set<String> = emptySet()
        val aggregatePlans = HashMap<Pair<Int, Int>, List<Step>>()
        val choicePlans = HashMap<Int, List<Step>>()
        var recursive: List<Int> = emptyList()

        /** Body indexes of the aggregates that are recursive in the rule's component. */
        var deferredAggregates: Set<Int> = emptySet()

        /** Body indexes of the positive aggregates whose elements depend positively on the component. */
        var positiveRecursiveAggregates: Set<Int> = emptySet()

        fun plan(deltaIndex: Int): List<Step> = plans.getOrPut(deltaIndex) {
            either<Set<String>, PlanResult> { planLiterals(this@RuleInfo, body.withIndex().toList(), emptySet(), deltaIndex) }
                .getOrElse { error("safety was established at compile time, but $text has unbound $it") }
                .steps
        }

        /** Slot of each variable of the statement in the bindings array. */
        val slots: Map<String, Int> = HashMap<String, Int>().also { m ->
            statement.mapTerms { t ->
                if (t is Term.Var) m.getOrPut(t.name) { m.size }
                t
            }
        }
        val slot: (String) -> Int = { slots.getValue(it) }

        /** Id of the atom matched by each positive body literal, in the instance being grounded. */
        val bodyMatched = IntArray(body.size)

        private val compiledPlans = HashMap<Int, CompiledRule>()

        /** Emitters by the variables bound when a body plan succeeds (the same set for every plan). */
        private val emitters = HashMap<Set<String>, Emitter>()

        /** The compiled body plan for [deltaIndex] (as in [plan]), with the emitter of its instances. */
        fun compiled(deltaIndex: Int): CompiledRule = compiledPlans.getOrPut(deltaIndex) {
            val plan = compilePlan(this, plan(deltaIndex), emptySet(), bodyMatched)
            CompiledRule(plan.ops, emitters.getOrPut(plan.bound) { Emitter(this, plan.bound, bodyMatched) })
        }
    }

    private fun compileAll(statements: List<Statement>): List<RuleInfo> =
        raise.mapOrAccumulate(statements, KaspError::plus) { st ->
            compileStatement(st, if (definitions) AggregateGuards.twice(st) else AggregateGuards.split(st)).also { splitConditions(it) }
        }

    /**
     * Compiles a statement. If it is unsafe, but only because a variable occurs in a sum or
     * difference that gringo would solve for it (`d(X-1)`, `Y = X+1`), the statement solved for it
     * (see [LinearSolving]) is compiled instead; if that is unsafe too, the error is that of the
     * statement as written. Before that, the aggregates with two guards are split (in [split]; see
     * [AggregateGuards]), and the local variables of the statement are renamed apart (see
     * [LocalVariables]); messages have the statement and the names as written.
     */
    context(_: Raise<KaspError>)
    private fun compileStatement(statement: Statement, split: Statement): RuleInfo {
        val text = Intervals.written(statement).toString()
        fun compiled(st: Statement): Either<KaspError, RuleInfo> = either { RuleInfo(st, text).also { compile(it) } }
        tailrec fun solving(st: Statement, result: Either<KaspError, RuleInfo>): Either<KaspError, RuleInfo> {
            val unsafe = result.leftOrNull() as? KaspError.UnsafeRule ?: return result
            val solved = LinearSolving.solve(st, unsafe.variables).getOrNull() ?: return result
            return solving(solved, compiled(solved))
        }
        val scoped = LocalVariables.renameApart(split)
        val written = compiled(scoped.statement)
        return solving(scoped.statement, written).getOrElse { written.mapLeft { it.named(scoped) }.bind() }
    }

    /**
     * Sets the [RuleInfo.elements] and [RuleInfo.parts] of a choice rule `{...} :- B.`: each element
     * `p : c` whose condition has a positive atom is also a rule `{p} :- B, c.` of its own (issue #25).
     * The grounder emits `{p} :- B, c` for each instance of the element anyway, so the instances of this
     * rule are ground rules of the choice rule. But an atom of `c` may be derived after the choice rule
     * was instantiated (in the same component): as a body literal, the condition makes the element be
     * instantiated for it, semi-naively (see [groundComponent]). Its atom also gets its own place in
     * the dependency order, which takes its own condition only (see [definingPart]). A condition
     * without positive atoms loses no element: a negative literal that is not certainly false is kept
     * in the ground rule, and comparisons are fixed.
     *
     * [info] is compiled already, so a rule that the grounder rejects as unsafe stays an error
     * (`{p(X) : q(X)} :- not r(X).`: `X` occurs in the body, which does not bind it), although its
     * elements as rules would be safe. Bounds have been rewritten into a constraint of their own by
     * [CoreRewriter]; a rule that still has them is left as it is.
     */
    context(_: Raise<KaspError>)
    private fun splitConditions(info: RuleInfo) {
        val rule = info.statement as? Rule ?: return
        val head = rule.head as? Choice ?: return
        if (head.lower != null || head.upper != null) return
        val (split, kept) = head.elements.partition { it.isSplit() }
        if (split.isEmpty()) return
        info.elements = split.map { e ->
            RuleInfo(Rule(Choice(listOf(ChoiceElement(e.atom))), rule.body + e.condition), info.text, Some(rule.body.size))
        }
        val rest = if (kept.isEmpty()) emptyList() else listOf(RuleInfo(Rule(Choice(kept), rule.body), info.text))
        info.parts = rest + info.elements
        info.elements.forEach { compile(it) }
    }

    private fun ChoiceElement.isSplit(): Boolean = condition.any { it is AtomLiteral && !it.negated }

    /**
     * The part of the rule [info] that is grounded with [component], if any.
     *
     * A rule whose head has atoms of several components (`a | q :- B.`) is grounded whole, once, with
     * the first of them. All its head atoms depend on all of `B`, so `B` has no atoms of later
     * components: its instances are all found there, and only there are the aggregates that are
     * recursive in the rule known. Grounding it again with the component of `q` would add the rule
     * once more, without the encoding of these aggregates, and `a` could support itself through them
     * (issue #32).
     *
     * Of a choice rule with [RuleInfo.elements], only the elements whose atoms are in [component] are
     * grounded with it. The conditions of the others may belong to later components. And an aggregate that is
     * recursive here is not in a later component, so an element of this component must not be grounded
     * with that one again: its aggregate would not be encoded there (see [markRecursiveAggregates]), and
     * the atom could support itself through it.
     */
    private fun definingPart(info: RuleInfo, component: Set<Signature>): RuleInfo? {
        if (info.headSignatures.none { it in component }) return null
        // Once a component with a head atom is complete, that atom is not pending any more.
        if (info.elements.isEmpty()) return info.takeIf { pending.containsAll(info.headSignatures) }
        if (component.containsAll(info.headSignatures)) return info
        val rule = info.statement as Rule
        val own = (rule.head as Choice).elements.filter { it.atom.signature in component }
        return RuleInfo(Rule(Choice(own), rule.body), info.text).also { part ->
            context(raise) { compile(part) }
            part.elements = info.elements.filter { e -> e.headSignatures.any { it in component } }
        }
    }

    /** Builds the evaluation plans of a rule; raises if the rule is unsafe or unsupported. */
    context(_: Raise<KaspError>)
    private fun compile(info: RuleInfo) {
        // The condition of an element of a choice rule was not checked there: neither is it here.
        info.body.take(info.conditionStart.getOrElse { info.body.size }).filterIsInstance<AtomLiteral>().forEach { l ->
            ensure(!l.atom.isNamed && !l.atom.isNavigation) { KaspError.UnknownSchema(Intervals.written(l.atom, info.statement).toString()) }
        }
        val main = planSafely(info, info.body, emptySet())
        info.plans[-1] = main.steps
        info.boundByBody = main.bound
        val bound = main.bound

        fun ensureBound(variables: Set<String>, by: Set<String>) {
            val missing = variables - by
            ensure(missing.isEmpty()) { unsafe(info, missing) }
        }

        val required = HashSet<String>()
        when (val h = info.head) {
            is Disjunction -> h.atoms.forEach { required += it.variables() }
            is Choice -> {
                listOfNotNull(h.lower, h.upper).forEach { it.term.collectVariables(required) }
                h.elements.forEachIndexed { i, e ->
                    val r = planSafely(info, e.condition, bound)
                    info.choicePlans[i] = r.steps
                    ensureBound(e.atom.variables(), r.bound)
                }
            }
            null -> Unit
        }
        if (info.statement is WeakConstraint) {
            info.statement.weight.collectVariables(required)
            info.statement.level.collectVariables(required)
            info.statement.terms.forEach { it.collectVariables(required) }
        }
        ensureBound(required, bound)

        info.body.forEachIndexed { i, l ->
            if (l !is AggregateLiteral) return@forEachIndexed
            ensure(l.aggregate.lower != null || l.aggregate.upper != null) {
                KaspError.GroundingError("aggregate without comparison: ${info.text}")
            }
            val globals = info.aggregateGlobals.getValue(i)
            l.aggregate.elements.forEachIndexed { j, e ->
                ensure(e.condition.none { it is AggregateLiteral }) {
                    KaspError.GroundingError("nested aggregates are not supported: ${info.text}")
                }
                val r = planSafely(info, e.condition, globals)
                info.aggregatePlans[i to j] = r.steps
                ensureBound(e.terms.flatMap { it.variables() }.toSet(), r.bound)
            }
        }
    }

    /** The error with the names that its variables have in the rule as written. */
    private fun KaspError.named(scoped: LocalVariables.Scoped): KaspError =
        if (this is KaspError.UnsafeRule) renamed(scoped.originalNames(variables)) else this

    /** The rule is unsafe: [unbound] are not bound. (A variable of [Intervals] is only unbound if one in its interval is.) */
    private fun unsafe(info: RuleInfo, unbound: Set<String>): KaspError.UnsafeRule {
        val variables = unbound.filterNot(Intervals::isFresh).toSet()
        return KaspError.UnsafeRule(info.text, variables, explained = LinearSolving.bindingUnclear(info.statement, variables))
    }

    /** Plans [literals] given the variables in [bound]; a variable left unbound makes the rule unsafe. */
    context(_: Raise<KaspError>)
    private fun planSafely(info: RuleInfo, literals: List<Literal>, bound: Set<String>): PlanResult =
        withError({ unbound: Set<String> -> unsafe(info, unbound) }) {
            planLiterals(info, literals.withIndex().toList(), bound, -1)
        }

    // ==========================================================================================
    // Planning: choose an evaluation order binding every variable
    // ==========================================================================================

    private sealed interface Step
    private class Match(
        val atom: Atom,
        val delta: Boolean,
        val argVars: List<Set<String>>,
        val arithmetic: BooleanArray,
        /** Index of the matched literal in the planned conjunction. */
        val literal: Int,
    ) : Step
    private class Filter(val comparison: Comparison) : Step
    private class Assign(val variable: String, val term: Term) : Step
    private class AggAssign(val index: Int, val literal: AggregateLiteral, val variable: String) : Step

    private class PlanResult(val steps: List<Step>, val bound: Set<String>)

    private fun containsArithmetic(t: Term): Boolean = when (t) {
        is Term.BinOp, is Term.Minus, is Term.Abs, is Term.Interval -> true
        is Term.Fn -> t.args.any { containsArithmetic(it) }
        else -> false
    }

    /**
     * The variable assigned by `X = #agg{...}` (or `#agg{...} = X`), if this literal is one. A
     * variable that occurs in the elements too is not: it is global there, so each of its values
     * has elements of its own, and the aggregate can only be evaluated (as a comparison) once
     * another literal binds it, as in gringo. (Assigning it grounded the elements with the variable
     * free, so every value of it got the elements of all the values: issue #26.) Nor is a variable of
     * [Intervals], which its interval binds: `#count{...} = 1..X` tests the values of the interval.
     */
    private fun assignedVariable(l: AggregateLiteral, bound: Set<String>): String? {
        if (l.negated) return null
        val inElements = l.aggregate.elementVariables()
        for (g in listOfNotNull(l.aggregate.lower, l.aggregate.upper)) {
            val t = g.term
            if (g.op == CmpOp.EQ && t is Term.Var && t.name !in bound && t.name !in inElements && !Intervals.isFresh(t.name)) return t.name
        }
        return null
    }

    /**
     * Orders [literals] so that every variable is bound before it is needed; raises the variables
     * that cannot be bound. Imperative on purpose: this is a greedy work-list loop.
     */
    context(_: Raise<Set<String>>)
    private fun planLiterals(
        info: RuleInfo,
        literals: List<IndexedValue<Literal>>,
        initiallyBound: Set<String>,
        deltaIndex: Int,
    ): PlanResult {
        val bound = initiallyBound.toMutableSet()
        val steps = ArrayList<Step>()
        val todo = literals.toMutableList()
        fun hasPositiveBinder(variable: String): Boolean {
            for (candidate in todo) {
                val literal = candidate.value as? AtomLiteral ?: continue
                if (literal.negated) continue
                val provides = HashSet<String>()
                val needs = HashSet<String>()
                for (arg in literal.atom.args) {
                    if (containsArithmetic(arg)) arg.collectVariables(needs) else arg.collectBindable(provides)
                }
                if (variable in provides && (bound + provides).containsAll(needs)) return true
            }
            return false
        }

        while (todo.isNotEmpty()) {
            var progressed = false
            val iterator = todo.iterator()
            while (iterator.hasNext()) {
                val [i, l] = iterator.next()
                when (l) {
                    is Comparison -> {
                        val lv = l.left.variables()
                        val rv = l.right.variables()
                        when {
                            bound.containsAll(lv) && bound.containsAll(rv) -> {
                                steps += Filter(l)
                            }
                            l.op == CmpOp.EQ && l.left is Term.Var && l.left.name !in bound && bound.containsAll(rv) -> {
                                steps += Assign(l.left.name, l.right); bound += l.left.name
                            }
                            l.op == CmpOp.EQ && l.right is Term.Var && l.right.name !in bound && bound.containsAll(lv) -> {
                                steps += Assign(l.right.name, l.left); bound += l.right.name
                            }
                            else -> continue
                        }
                        iterator.remove(); progressed = true
                    }
                    is AtomLiteral -> if (l.negated && bound.containsAll(l.atom.variables())) {
                        iterator.remove(); progressed = true
                    }
                    is AggregateLiteral -> {
                        val globals = info.aggregateGlobals[i] ?: l.aggregate.variables()
                        val v = assignedVariable(l, bound)
                        if (v != null && bound.containsAll(globals - v) && !(definitions && hasPositiveBinder(v))) {
                            steps += AggAssign(i, l, v); bound += v
                            iterator.remove(); progressed = true
                        } else if (v == null && bound.containsAll(globals)) {
                            iterator.remove(); progressed = true
                        }
                    }
                }
            }
            if (progressed) continue

            // Pick the next positive atom to match.
            var best: IndexedValue<Literal>? = null
            var bestScore = Int.MIN_VALUE
            for (candidate in todo) {
                val l = candidate.value
                if (l !is AtomLiteral || l.negated) continue
                val provides = HashSet<String>()
                val needs = HashSet<String>()
                for (a in l.atom.args) {
                    if (containsArithmetic(a)) a.collectVariables(needs) else a.collectBindable(provides)
                }
                if (!(bound + provides).containsAll(needs)) continue
                val groundArgs = l.atom.args.count { bound.containsAll(it.variables()) }
                val score = (if (candidate.index == deltaIndex) 1_000_000 else 0) + groundArgs * 100 - (provides - bound).size
                if (score > bestScore) {
                    best = candidate; bestScore = score
                }
            }
            if (best == null) {
                val unbound = todo.flatMap { it.value.variables() }.toSet() - bound
                raise(unbound.ifEmpty { setOf("?") })
            }
            val atom = (best.value as AtomLiteral).atom
            steps += Match(
                atom,
                best.index == deltaIndex,
                atom.args.map { it.variables() },
                BooleanArray(atom.args.size) { containsArithmetic(atom.args[it]) },
                best.index,
            )
            atom.args.forEach { if (!containsArithmetic(it)) it.collectBindable(bound) }
            todo.remove(best)
        }
        return PlanResult(steps, bound)
    }

    // ==========================================================================================
    // Compilation: each plan becomes an array of operations over the slots of the rule's variables
    // ==========================================================================================

    /**
     * Compiled plan step. Steps are compiled for the variables that are bound when they run, so a
     * [MatchOp] knows its index and the positions of its key, and terms are closures over slots.
     */
    private sealed interface Op

    /** Matches an atom against its relation, by index on the arguments that are bound. */
    private class MatchOp(
        val signature: Signature,
        val delta: Boolean,
        /** Arguments that are ground when the step runs (bit i for argument i); 0 scans the relation. */
        val mask: Long,
        /** Evaluates the key: the arguments in [mask], in order. */
        val key: Array<Ev>,
        /** Arguments matched by unification: positions and patterns. */
        val patternAt: IntArray,
        val patterns: Array<Pat>,
        /** Arithmetic arguments outside the key, compared after unification: positions and terms. */
        val checkAt: IntArray,
        val checks: Array<Ev>,
        /** Where to record the id of the matched atom: [matched] at the index of the literal. */
        val matched: IntArray,
        val literal: Int,
        /**
         * Slots of the arguments at [patternAt] if they are distinct variables that are unbound when
         * the step runs, and there are no [checks]: then matching only binds them, without a trail.
         */
        val bindsOnly: IntArray?,
    ) : Op {
        var relation: Relation? = null
        var index: HashMap<Any, IntList>? = null

        /** The comparisons right after this step, tested before going deeper, and the step after them. */
        var filters: Array<FilterOp> = emptyArray()
        var next: Int = 0

        /** The index of this step in its plan. */
        var position: Int = 0

        /** Key of a lookup on several arguments; only used for the lookup, never stored. */
        val buffer = ArrayList<Term>(key.size)

        /** Unifies with the atom at position [p] of [columns]; the bindings it makes are on [trail]. */
        fun unify(columns: Array<Array<Any?>>, p: Int, b: Bindings, trail: IntList): Boolean {
            for (j in patterns.indices) if (!patterns[j].unify(columns[patternAt[j]][p]!!, b, trail)) return false
            for (j in checks.indices) {
                val g = columns[checkAt[j]][p]!!
                if (g is Term.Num) {
                    val v = checks[j].num(b)
                    if (v != NO_NUM) {
                        if (v != g.value) return false
                        continue
                    }
                }
                if (checks[j].eval(b) != g) return false
            }
            return true
        }
    }

    /** A comparison; [leftValues] and [rightValues] are given for `l = r` with intervals: some value of l is one of r. */
    private class FilterOp(val op: CmpOp, val left: Ev, val right: Ev, val leftValues: Ex?, val rightValues: Ex?) : Op {
        // The outcome of the comparison for each order of the operands.
        private val ifLess = op.holds(-1)
        private val ifEqual = op.holds(0)
        private val ifGreater = op.holds(1)

        fun holds(b: Bindings): Boolean {
            if (leftValues != null && rightValues != null) return leftValues.meets(rightValues, b)
            val x = left.num(b)
            if (x != NO_NUM) {
                val y = right.num(b)
                if (y != NO_NUM) return if (x < y) ifLess else if (x == y) ifEqual else ifGreater
            }
            return holdsForTerms(b)
        }

        private fun holdsForTerms(b: Bindings): Boolean {
            val l = left.eval(b) ?: return false
            val r = right.eval(b) ?: return false
            val c = TermOrder.compare(l, r)
            return if (c < 0) ifLess else if (c == 0) ifEqual else ifGreater
        }
    }

    /** Binds [slot] to the value of [value], or to each value of [values] if the term has intervals. */
    private class AssignOp(val slot: Int, val value: Ev, val values: Ex?) : Op

    /** Assigns [slot] each value of [aggregate]; [globalSlots]: see [memoized]. */
    private class AggAssignOp(val index: Int, val slot: Int, val aggregate: CompiledAggregate, val globalSlots: IntArray?) : Op

    private class CompiledPlan(val ops: Array<Op>, val bound: Set<String>)

    private class CompiledRule(val ops: Array<Op>, val emitter: Emitter)

    /**
     * Compiles [steps] for the variables in [initiallyBound] (the variables bound when the plan runs);
     * each match records the id of its atom in [matched], at the index of its literal.
     */
    private fun compilePlan(info: RuleInfo, steps: List<Step>, initiallyBound: Set<String>, matched: IntArray): CompiledPlan {
        val bound = HashSet(initiallyBound)
        val ops = ArrayList<Op>(steps.size)
        for (s in steps) {
            ops += when (s) {
                is Match -> compileMatch(info, s, bound, matched).also {
                    s.atom.args.forEachIndexed { i, a -> if (!s.arithmetic[i]) a.collectBindable(bound) }
                }
                is Filter -> {
                    val c = s.comparison
                    val intervals = c.op == CmpOp.EQ && (c.left.hasInterval() || c.right.hasInterval())
                    FilterOp(
                        c.op,
                        c.left.compile(info.slot),
                        c.right.compile(info.slot),
                        if (intervals) c.left.compileExpansion(info.slot) else null,
                        if (intervals) c.right.compileExpansion(info.slot) else null,
                    )
                }
                is Assign -> AssignOp(
                    info.slot(s.variable),
                    s.term.compile(info.slot),
                    if (s.term.hasInterval()) s.term.compileExpansion(info.slot) else null,
                ).also { bound += s.variable }
                is AggAssign -> AggAssignOp(
                    s.index,
                    info.slot(s.variable),
                    // The elements are grounded before the assigned variable is bound.
                    CompiledAggregate(info, s.index, s.literal, HashSet(bound)),
                    info.memoSlots(s.index),
                ).also { bound += s.variable }
            }
        }
        val array = ops.toTypedArray()
        for ((i, op) in array.withIndex()) {
            if (op !is MatchOp) continue
            var next = i + 1
            while (next < array.size && array[next] is FilterOp) next++
            op.filters = Array(next - i - 1) { array[i + 1 + it] as FilterOp }
            op.next = next
            op.position = i
        }
        return CompiledPlan(array, bound)
    }

    private fun compileMatch(info: RuleInfo, s: Match, bound: Set<String>, matched: IntArray): MatchOp {
        val args = s.atom.args
        var mask = 0L
        val key = ArrayList<Ev>()
        val patternAt = IntList()
        val patterns = ArrayList<Pat>()
        val checkAt = IntList()
        val checks = ArrayList<Ev>()
        for (i in args.indices) {
            when {
                args.size < 64 && bound.containsAll(s.argVars[i]) -> {
                    key += args[i].compile(info.slot)
                    mask = mask or (1L shl i)
                }
                s.arithmetic[i] -> {
                    checkAt.add(i); checks += args[i].compile(info.slot)
                }
                else -> {
                    patternAt.add(i); patterns += args[i].compilePattern(info.slot)
                }
            }
        }
        val free = patternAt.toList().map { args[it] }
        val bindsOnly = if (checks.isEmpty() && free.all { it is Term.Var && it.name !in bound } && free.distinct().size == free.size) {
            IntArray(free.size) { info.slot((free[it] as Term.Var).name) }
        } else {
            null
        }
        return MatchOp(
            s.atom.signature, s.delta, mask, key.toTypedArray(),
            patternAt.toIntArray(), patterns.toTypedArray(), checkAt.toIntArray(), checks.toTypedArray(),
            matched, s.literal, bindsOnly,
        )
    }

    /** An atom with compiled arguments. */
    private class CompiledAtom(atom: Atom, slot: (String) -> Int) {
        val predicate = atom.predicate
        val signature = atom.signature
        private val args = Array(atom.args.size) { atom.args[it].compile(slot) }
        private val values: List<Ex>? = if (atom.args.any { it.hasInterval() }) atom.args.map { it.compileExpansion(slot) } else null

        fun instantiate(b: Bindings): Atom? {
            val out = ArrayList<Term>(args.size)
            for (a in args) out += a.eval(b) ?: return null
            return Atom(predicate, out)
        }

        /** The number of ground atoms that [expand] gives, or more. */
        fun count(b: Bindings): Long = values?.fold(1L) { n, v -> saturatedProduct(n, v.count(b)) } ?: 1L

        /** The ground atoms of a head atom: several if it has intervals. */
        fun expand(b: Bindings): List<Atom> =
            if (values == null) listOfNotNull(instantiate(b)) else cartesian(values.map { it.expand(b) }).map { Atom(predicate, it) }
    }

    /** A conjunction compiled for grounding (see [groundBody]). */
    private class CompiledBody(val literals: List<CompiledLiteral>)

    private sealed interface CompiledLiteral
    /** A literal; if [matched] is given, a positive literal reads the id of its atom there (at [index]). */
    private class AtomLit(val atom: CompiledAtom, val negated: Boolean, val matched: IntArray?, val index: Int) : CompiledLiteral
    /**
     * An aggregate literal, compiled when first grounded (often never: assignments decide most).
     * [deferred] if it is recursive (left out while its component is grounded), [encoded] if its
     * monotone part is encoded by rules; [globalSlots]: see [memoized].
     */
    private class AggLit(
        val index: Int,
        val negated: Boolean,
        val deferred: Boolean,
        val encoded: Boolean,
        val text: String,
        val globalSlots: IntArray?,
        aggregate: () -> CompiledAggregate,
    ) : CompiledLiteral {
        val aggregate by lazy(LazyThreadSafetyMode.NONE, aggregate)
    }

    /**
     * Compiles [literals] for grounding with the variables in [bound]; comparisons are left to the plan.
     * [matched] holds the atoms matched by the plan of [literals], if it was planned from them.
     */
    private fun compileBody(info: RuleInfo, literals: List<Literal>, bound: Set<String>, matched: IntArray?): CompiledBody =
        CompiledBody(
            literals.mapIndexedNotNull { i, l ->
                when (l) {
                    is AtomLiteral -> AtomLit(CompiledAtom(l.atom, info.slot), l.negated, matched, i)
                    is Comparison -> null
                    is AggregateLiteral -> {
                        val inBody = literals === info.body
                        AggLit(
                            i,
                            l.negated,
                            deferred = inBody && i in info.deferredAggregates,
                            encoded = inBody && i in info.positiveRecursiveAggregates,
                            text = info.text,
                            globalSlots = if (inBody) info.memoSlots(i) else null,
                        ) { CompiledAggregate(info, i, l, bound) }
                    }
                }
            },
        )

    private class CompiledElement(val ops: Array<Op>, val terms: Array<Ev>, val condition: CompiledBody)

    /**
     * The aggregate literal at body index [index], compiled for the variables in [bound].
     */
    private inner class CompiledAggregate(info: RuleInfo, index: Int, literal: AggregateLiteral, bound: Set<String>) {
        val function = literal.aggregate.function
        val elements = literal.aggregate.elements.indices.map { j ->
            val e = literal.aggregate.elements[j]
            val matched = IntArray(e.condition.size)
            val plan = compilePlan(info, info.aggregatePlans.getValue(index to j), bound, matched)
            // The plans are those of the body aggregate at the same index; they were planned from the
            // conditions of this aggregate only if it is that one.
            val planned = info.body.getOrNull(index) === literal
            CompiledElement(
                plan.ops,
                Array(e.terms.size) { e.terms[it].compile(info.slot) },
                compileBody(info, e.condition, plan.bound, matched.takeIf { planned }),
            )
        }

        /** The guards as `AGG op value`. An assignment has one, on the variable it binds (see [AggregateGuards]). */
        val guards: List<Pair<CmpOp, Ev>> = buildList {
            literal.aggregate.lower?.let { g -> add(g.op.flip() to g.term.compile(info.slot)) }
            literal.aggregate.upper?.let { g -> add(g.op to g.term.compile(info.slot)) }
        }
    }

    private class CompiledChoice(val ops: Array<Op>, val condition: CompiledBody, val atom: CompiledAtom)

    /**
     * Turns the bindings of a successful body into ground rules, for the variables in [bound]; the
     * plan of the body records the atoms it matches in [matched].
     */
    private inner class Emitter(info: RuleInfo, bound: Set<String>, matched: IntArray) {
        val statement = info.statement
        val text = info.text
        val external = info.external

        /** Whether the rule has aggregates that are encoded if they are recursive in the ground rule. */
        val encodes = info.positiveRecursiveAggregates.isNotEmpty()
        val body = compileBody(info, info.body, bound, matched)
        val heads: List<CompiledAtom> = (info.head as? Disjunction)?.atoms?.map { CompiledAtom(it, info.slot) } ?: emptyList()
        val choices: List<CompiledChoice> = (info.head as? Choice)?.elements?.mapIndexed { i, e ->
            val matched = IntArray(e.condition.size)
            val plan = compilePlan(info, info.choicePlans.getValue(i), bound, matched)
            CompiledChoice(plan.ops, compileBody(info, e.condition, plan.bound, matched), CompiledAtom(e.atom, info.slot))
        } ?: emptyList()
        val weight: Ev? = (statement as? WeakConstraint)?.weight?.compile(info.slot)
        val level: Ev? = (statement as? WeakConstraint)?.level?.compile(info.slot)
        val terms: List<Ev> = (statement as? WeakConstraint)?.terms?.map { it.compile(info.slot) } ?: emptyList()
    }

    // ==========================================================================================
    // Instantiation
    // ==========================================================================================

    /** Slots bound by the matches in progress, undone by each match when it moves on. */
    private val trail = IntList(64)

    private fun instantiate(info: RuleInfo, deltaIndex: Int) {
        val rule = info.compiled(deltaIndex)
        aggResults.clear()
        split = if (tasks == null) null else split(info, deltaIndex, rule.ops)
        execute(rule.ops, 0, arrayOfNulls<Any>(info.slots.size), Leaf(rule.emitter, null))
        split = null
    }

    /**
     * [compute], the evaluation of [owner] (an aggregate literal or assignment in the body of a choice
     * rule) for [b], memoized by the values of [globalSlots], if given: if an element `p : c` of a choice
     * rule `{...} :- B.` is being instantiated as the rule `{p} :- B, c.`, for new atoms of `c` (see
     * [groundComponent]). It has an instance for each binding of `B` and `c`, and so have the other
     * elements of the choice rule, but the aggregates of `B` depend on their global variables only
     * (their elements are planned from these, and the guards have no others). The evaluations are
     * shared by the elements of the choice rule in one round (see [forElements]), whose rules have
     * the same `B`, hence the same [owner]s, with the same global variables: a variable that an
     * aggregate shares with an element is bound by the rest of `B`, or the choice rule is unsafe.
     *
     * A memoized evaluation is the one that [compute] would give at any time while the component is
     * grounded. These rules are never instantiated in full (the choice rule is), so they neither prune
     * ([prunesDeferred]) nor spend the [PRUNING_BUDGET], nor are they probed or emitted once the
     * component is complete. While it is grounded, their [AggLit.deferred] aggregates are left out;
     * one that may assign a variable is instantiated in full only. The others have all their elements,
     * which are in lower components.
     *
     * The memo is bounded, because an instance that a later literal drops leaves nothing that needs its
     * aggregates, and a ground aggregate may have many elements: [aggMemo] keeps evaluations until their
     * [memoWeight] reaches [AGG_MEMO_WEIGHT], and then no more, and [aggLast] keeps the last evaluation of
     * each aggregate, whatever its weight. One that is not kept is made again. While atoms are only made
     * possible, only the decision is kept, not the ground aggregate (see [memoizable]). No other thread evaluates
     * these aggregates: a part of a rule with a head ends before them (see [Split]).
     */
    private inline fun memoized(globalSlots: IntArray?, owner: Int, b: Bindings, compute: () -> Any): Any {
        if (globalSlots == null) return compute()
        val key: Any = when (globalSlots.size) {
            0 -> owner
            1 -> Pair(owner, b[globalSlots[0]])
            else -> Pair(owner, List(globalSlots.size) { b[globalSlots[it]] })
        }
        val last = aggLast[owner]
        if (last != null && last.key == key) return last.value
        val value = aggMemo[key] ?: compute().also { v ->
            val weight = memoWeight(v)
            if (weight <= AGG_MEMO_WEIGHT - aggMemoWeight) {
                aggMemo[key] = v
                aggMemoWeight += weight
            }
        }
        if (last == null) {
            aggLast[owner] = LastEvaluation(key, value)
        } else {
            last.key = key
            last.value = value
        }
        return value
    }

    /** [result] without its ground aggregate if atoms are only made possible: nothing reads the body then (see [emitPossible]). */
    private fun memoizable(result: AggResult): AggResult = if (possibleOnly && result is AggResult.Keep) AggResult.Undecided else result

    /**
     * The weight of a memoized evaluation (see [memoized]): one, plus the elements of the ground aggregates
     * it holds (a Long: the values of an assignment may share many elements).
     */
    private fun memoWeight(v: Any): Long = when (v) {
        is AggResult.Keep -> 1L + v.aggregate.elements.size
        is List<*> -> v.sumOf { p -> 1L + (((p as Pair<*, *>).second as? AggResult.Keep)?.aggregate?.elements?.size ?: 0) }
        else -> 1L
    }

    /** A memoized evaluation that drops the instance (see [memoized]). */
    private object Dropped

    private fun execute(ops: Array<Op>, i: Int, b: Bindings, leaf: (Bindings) -> Unit) {
        // Comparisons only test the bindings: run them in a loop rather than one call deeper each.
        var j = i
        while (j < ops.size) {
            val s = ops[j]
            if (s !is FilterOp) break
            if (!s.holds(b)) return
            j++
        }
        if (j == ops.size) {
            leaf(b); return
        }
        when (val s = ops[j]) {
            is MatchOp -> match(s, ops, b, leaf)
            is AssignOp -> assign(s, ops, j, b, leaf)
            is AggAssignOp -> assignAggregate(s, ops, j, b, leaf)
            is FilterOp -> error("comparisons are tested above")
        }
    }

    private fun assign(s: AssignOp, ops: Array<Op>, i: Int, b: Bindings, leaf: (Bindings) -> Unit) {
        if (s.values == null) {
            val v = s.value.eval(b) ?: return
            b[s.slot] = v
            execute(ops, i + 1, b, leaf)
            b[s.slot] = null
        } else {
            if (definitions) spend(saturatedProduct(WORK_PER_VALUE, s.values.count(b)))
            for (v in s.values.expand(b)) {
                checkStopped()
                b[s.slot] = v
                execute(ops, i + 1, b, leaf)
                b[s.slot] = null
            }
        }
    }

    private fun assignAggregate(s: AggAssignOp, ops: Array<Op>, i: Int, b: Bindings, leaf: (Bindings) -> Unit) {
        val agg = s.aggregate
        val bound = b[s.slot] as? Term
        if (definitions && bound != null) {
            val elements = groundAggregateElements(agg, b)
            val result = decide(agg.function, elements, listOf(GGuard(CmpOp.EQ, bound)), rangeIfUsed(agg.function, elements))
            if (result != AggResult.False) {
                aggResults[s.index] = result
                execute(ops, i + 1, b, leaf)
                aggResults.remove(s.index)
            }
            return
        }
        if (s.globalSlots != null) {
            @Suppress("UNCHECKED_CAST")
            val assignments = memoized(s.globalSlots, s.index.inv(), b) { assignments(agg, b) } as List<Pair<Term, AggResult>>
            for ((v, result) in assignments) {
                checkStopped()
                b[s.slot] = v
                aggResults[s.index] = result
                execute(ops, i + 1, b, leaf)
                aggResults.remove(s.index)
                b[s.slot] = null
            }
            return
        }
        val elements = groundAggregateElements(agg, b)
        val range = rangeIfUsed(agg.function, elements)
        for (v in candidateValues(agg.function, elements)) {
            checkStopped()
            b[s.slot] = v
            val result = decide(agg.function, elements, listOf(GGuard(CmpOp.EQ, v)), range)
            if (result != AggResult.False) {
                aggResults[s.index] = result
                execute(ops, i + 1, b, leaf)
                aggResults.remove(s.index)
            }
            b[s.slot] = null
        }
    }

    /** The values of an assignment by [agg] for [b], with the aggregate for each, as [assignAggregate] finds them. */
    private fun assignments(agg: CompiledAggregate, b: Bindings): List<Pair<Term, AggResult>> {
        val elements = groundAggregateElements(agg, b)
        val range = rangeIfUsed(agg.function, elements)
        return candidateValues(agg.function, elements).mapNotNull { v ->
            checkStopped()
            val result = decide(agg.function, elements, listOf(GGuard(CmpOp.EQ, v)), range)
            if (result == AggResult.False) null else v to memoizable(result)
        }
    }

    private fun match(s: MatchOp, ops: Array<Op>, b: Bindings, leaf: (Bindings) -> Unit) {
        visits++
        if (definitions) spend(1)
        val rel = s.relation ?: (relations[s.signature] ?: return).also { s.relation = it }
        // Atoms added while the match runs (by its own rule instances) are not visited.
        val from: Int
        val until: Int
        if (s.delta) {
            val range = delta[s.signature] ?: return
            from = range.first; until = range.last + 1
        } else {
            from = 0; until = rel.size
        }
        if (s.mask == 0L) {
            val end = minOf(until, rel.size)
            if (split != null && matchInParallel(s, rel, from, end, null, 0, ops, b, leaf)) return
            matchCandidates(s, rel.columns, rel.ids.array(), from, end, null, 0, 0, ops, b, leaf)
            return
        }
        val key: Any = if (s.key.size == 1) {
            s.key[0].eval(b) ?: return
        } else {
            val buffer = s.buffer
            buffer.clear()
            for (k in s.key) buffer += k.eval(b) ?: return
            buffer
        }
        val index = s.index ?: rel.index(s.mask).also { s.index = it }
        val hits = index[key] ?: return
        if (split != null && matchInParallel(s, rel, from, until, hits.array(), hits.size, ops, b, leaf)) return
        matchCandidates(s, rel.columns, rel.ids.array(), from, until, hits.array(), 0, hits.size, ops, b, leaf)
    }

    /**
     * Matches the atoms at positions [from] until [until] of a relation (only those in [hits], from
     * index [firstHit] until [endHit], if given), and continues the plan for each one that matches
     * and passes the comparisons after the step. [columns] and [ids] are the relation's arrays when
     * the match starts: they hold these atoms even if the relation grows meanwhile.
     */
    private fun matchCandidates(
        s: MatchOp,
        columns: Array<Array<Any?>>,
        ids: IntArray,
        from: Int,
        until: Int,
        hits: IntArray?,
        firstHit: Int,
        endHit: Int,
        ops: Array<Op>,
        b: Bindings,
        leaf: (Bindings) -> Unit,
    ) {
        val batch = batch ?: return matchRange(s, columns, ids, from, until, hits, firstHit, endHit, ops, b, leaf)
        // In a part of a split rule: give up soon once the part is no longer wanted.
        var lo = if (hits == null) from else firstHit
        val hi = if (hits == null) until else endHit
        while (lo < hi) {
            if (batch.stopped) throw EndPart()
            val next = if (hi - lo > STOP_CHECK) lo + STOP_CHECK else hi
            if (hits == null) {
                matchRange(s, columns, ids, lo, next, null, 0, 0, ops, b, leaf)
            } else {
                matchRange(s, columns, ids, from, until, hits, lo, next, ops, b, leaf)
            }
            lo = next
        }
    }

    /**
     * In a part of a split rule, gives up now and then (every [STOP_CHECK] calls) once the part is no
     * longer wanted: for loops over the values of an interval or an aggregate, which may be long.
     */
    private fun checkStopped() {
        val batch = batch ?: return
        if (++steps and (STOP_CHECK - 1) == 0 && batch.stopped) throw EndPart()
    }

    private var steps = 0

    private fun matchRange(
        s: MatchOp,
        columns: Array<Array<Any?>>,
        ids: IntArray,
        from: Int,
        until: Int,
        hits: IntArray?,
        firstHit: Int,
        endHit: Int,
        ops: Array<Op>,
        b: Bindings,
        leaf: (Bindings) -> Unit,
    ) {
        val candidates = if (hits == null) until - from else endHit - firstHit
        visits += candidates
        if (definitions) spend(candidates.toLong())
        val slots = s.bindsOnly
        if (slots != null) {
            val at = s.patternAt
            forEachPosition(from, until, hits, firstHit, endHit) { p ->
                // The slots are unbound: bind them, and leave them bound until the next candidate.
                for (k in slots.indices) b[slots[k]] = columns[at[k]][p]
                s.matched[s.literal] = ids[p]
                if (passes(s.filters, b)) execute(ops, s.next, b, leaf)
            }
            for (slot in slots) b[slot] = null
        } else {
            forEachPosition(from, until, hits, firstHit, endHit) { p ->
                val mark = trail.size
                if (s.unify(columns, p, b, trail)) {
                    s.matched[s.literal] = ids[p]
                    if (passes(s.filters, b)) execute(ops, s.next, b, leaf)
                }
                while (trail.size > mark) b[trail.removeLast()] = null
            }
        }
    }

    private inline fun forEachPosition(from: Int, until: Int, hits: IntArray?, firstHit: Int, endHit: Int, action: (Int) -> Unit) {
        if (hits == null) {
            for (p in from until until) action(p)
        } else {
            for (j in firstHit until endHit) {
                val p = hits[j]
                if (p >= from && p < until) action(p)
            }
        }
    }

    private fun passes(filters: Array<FilterOp>, b: Bindings): Boolean {
        for (f in filters) if (!f.holds(b)) return false
        return true
    }

    // ---- parallel instantiation --------------------------------------------------------------

    /** Runs parts of a join on several threads; `null` if the program is grounded on one. */
    private var tasks: OrderedTasks? = null

    /** How the rule being instantiated is split, or `null` if it runs on this thread only. */
    private var split: Split? = null

    /** Grounders for the other threads, when not in use. */
    private val idle = ConcurrentLinkedQueue<Grounder>()

    /** The plans whose split did not pay off: from then on they run on this thread only. */
    private val unprofitable = HashSet<Array<Op>>()

    /** The candidates visited by matches (and their lookups), and the instances emitted: they tell whether a split may pay off. */
    private var visits = 0L
    private var emitted = 0L

    /** For a grounder that grounds a part: the batch of the part, which says when to give up. */
    private var batch: OrderedTasks.Batch? = null

    /** For a grounder that grounds a part: the words that the parts of its round hold, and those of its own part. */
    private var memory: AtomicLong? = null
    private var partWords = 0L

    /**
     * Records that the part holds [words] more words; ends it if it then holds more than
     * [GroundParallelism.partBudget], or the parts of its round more than [GroundParallelism.budget].
     */
    private fun charge(words: Long) {
        val all = memory!!.addAndGet(words)
        partWords += words
        if (partWords > parallelism.partBudget || all > parallelism.budget) throw EndPart()
    }

    /**
     * How the instantiation of a rule is divided between threads so that the ground program stays the
     * same. The candidates of one match (the first with enough of them) are divided into consecutive
     * parts. For each part, a grounder of its own, on any thread, runs the steps from that match up to
     * step [cut]; this thread then takes the results in the order of the parts. What these steps do
     * must not depend on the instances emitted meanwhile, nor change anything shared:
     *  - A rule with a head makes atoms possible and certain and numbers them. The other threads only
     *    run the join: the steps before the first one (other than the first match, whose candidates
     *    are fixed when it starts) that reads a relation the rule adds to, and before the first
     *    aggregate after that match (grounding its elements may number atoms). They record the
     *    bindings, and this thread goes on from there, for one instance after the other, just as if it
     *    had done the join.
     *  - A constraint or weak constraint ([whole]) is grounded when all atoms are known, and adds
     *    none: the other threads do everything but add the ground rules to the output.
     *
     * A part holds at most [GroundParallelism.partBudget] words, and the parts computed ahead at most
     * [GroundParallelism.budget] together. A part that would hold more, or that fails, ends after the
     * last complete chunk of its candidates. The other parts are then stopped, and this thread grounds
     * the rest of that part itself, as on one thread: also the error, if any, is then raised here,
     * where it is due.
     */
    private class Split(
        val info: RuleInfo,
        val deltaIndex: Int,
        val ops: Array<Op>,
        val cut: Int,
        val whole: Boolean,
        /** By step: an estimate of the candidates that the matches after it, before [cut], visit per candidate. */
        val visitsPerCandidate: LongArray,
    ) {
        /** Set once a split of the rule did not pay off (see [unprofitable]). */
        var unprofitable: Boolean = false

        /** Whether this thread has grounded a sample of the instances, which tells whether the split may pay off. */
        var sampled: Boolean = false

        /** The parts consumed so far, the time it took to ground them, and the time it took this thread to take their results. */
        var parts: Int = 0
        var otherNanos: Long = 0
        var ownNanos: Long = 0

        /** For a rule with a head: the candidates visited by the first part and the parts consumed, and the instances they found. */
        var visits: Long = 0
        var instances: Long = 0
    }

    /** The instances found in one part of a split match: their bindings, or for a whole rule its output. */
    private class Part(
        val bindings: Array<Any?>,
        val matched: IntArray,
        val instances: Int,
        val rules: Collection<GRule>,
        val weak: Collection<GWeak>,
        val inconsistent: Boolean,
        /** The candidates of the part, from the first of the split match's: [done] until [end] are left to the calling thread. */
        val first: Int,
        val done: Int,
        val end: Int,
        /** Whether the part ended with an error (which the calling thread meets again, as on one thread). */
        val failed: Boolean,
        /** An error that shows a bug in the division of work: thrown when the part is due. */
        val bug: Throwable?,
        /** The time it took to ground the part. */
        val nanos: Long,
        /** The words it holds, as charged to its round. */
        val words: Long,
        /** The candidates it visited. */
        val visits: Long,
    )

    /**
     * The bindings and matched atoms of the instances found by a part of a split rule with a head. Room
     * for more is [charge]d first, a word for each binding and matched atom.
     */
    private class PartBuffer(private val width: Int, private val matched: IntArray, private val charge: (Long) -> Unit) {
        var instances: Int = 0
        private var capacity = 0
        var bindings: Array<Any?> = arrayOfNulls(0)
        var atoms: IntArray = IntArray(0)

        fun add(b: Bindings) {
            if (instances == capacity) {
                val more = maxOf(8, capacity)
                charge(more.toLong() * (width + matched.size))
                capacity += more
                bindings = bindings.copyOf(capacity * width)
                atoms = atoms.copyOf(capacity * matched.size)
            }
            System.arraycopy(b, 0, bindings, instances * width, width)
            System.arraycopy(matched, 0, atoms, instances * matched.size, matched.size)
            instances++
        }
    }

    /**
     * What is done with an instance of a rule: emit it, or record it in [buffer]. One class for both
     * keeps the call at the end of [execute] the same whether a rule is split.
     */
    private inner class Leaf(private val emitter: Emitter?, private val buffer: PartBuffer?) : (Bindings) -> Unit {
        override fun invoke(b: Bindings) {
            if (buffer != null) return buffer.add(b)
            emitted++
            emit(emitter!!, b)
        }
    }

    /** Ends a part early, without a stack trace. */
    private class EndPart : RuntimeException(null, null, false, false)

    /** The steps of a split plan, compiled for one grounder: matching uses buffers inside the steps. */
    private class SplitPlan(val ops: Array<Op>, val emitter: Emitter?, val matched: IntArray)

    private val splitPlans = HashMap<Pair<RuleInfo, Int>, SplitPlan>()

    /** How to split the rule with the plan [ops]; `null` if it cannot be split or is too small. */
    private fun split(info: RuleInfo, deltaIndex: Int, ops: Array<Op>): Split? {
        if (ops in unprofitable) return null
        val whole = info.head == null
        val firstMatch = ops.indexOfFirst { it is MatchOp }
        val cut = ops.indices.firstOrNull { i ->
            val op = ops[i]
            !whole && i > firstMatch && (op is AggAssignOp || op is MatchOp && (op.delta || op.signature in info.headSignatures))
        } ?: ops.size
        if (firstMatch < 0) return null

        val matches = (firstMatch until cut).mapNotNull { ops[it] as? MatchOp }
        for (m in matches) if (m.relation == null) m.relation = relations[m.signature] ?: return null
        fun size(m: MatchOp): Long = (if (m.delta) delta[m.signature]?.run { last - first + 1 } ?: 0 else m.relation!!.size).toLong()
        fun work(perCandidate: (MatchOp) -> Long) = matches.fold(1L) { n, m -> minOf(n * maxOf(perCandidate(m), 1), Int.MAX_VALUE.toLong()) }
        // An upper bound first: the indexes are only built if they may be used.
        if (work(::size) < parallelism.minWork) return null
        fun visits(m: MatchOp): Long {
            if (m.mask == 0L) return size(m)
            val index = m.index ?: m.relation!!.index(m.mask).also { m.index = it }
            return size(m) / maxOf(index.size, 1)
        }
        val visitsPerCandidate = LongArray(cut) { 1 }
        var below = 1L
        for (m in matches.asReversed()) {
            visitsPerCandidate[m.position] = below
            below = minOf(below * maxOf(visits(m), 1), Int.MAX_VALUE.toLong())
        }
        return if (below < parallelism.minWork) null else Split(info, deltaIndex, ops, cut, whole, visitsPerCandidate)
    }

    /**
     * Matches like [matchCandidates], but on several threads, if [s] is a match of [split] with enough
     * candidates; returns whether it did.
     */
    private fun matchInParallel(
        s: MatchOp,
        rel: Relation,
        from: Int,
        until: Int,
        hits: IntArray?,
        hitCount: Int,
        ops: Array<Op>,
        b: Bindings,
        leaf: (Bindings) -> Unit,
    ): Boolean {
        val split = split
        if (split == null || ops !== split.ops || s.position >= split.cut || split.unprofitable) return false
        val candidates = if (hits == null) until - from else hitCount
        val perCandidate = split.visitsPerCandidate[s.position]
        if (candidates == 0 || candidates * perCandidate < parallelism.minWork) return false
        // With few candidates here, or much work for each, divide those of a later match instead
        // (for every candidate here): parts of one candidate would be few, or large.
        val deeper = candidates < 2 * parallelism.threads && perCandidate >= parallelism.minWork ||
            perCandidate > DEEPER_SPLIT * parallelism.partWork
        if (deeper && (s.next until split.cut).any { ops[it] is MatchOp }) return false

        val perPart = (parallelism.partWork / perCandidate).coerceIn(1, candidates.toLong()).toInt()
        val columns = rel.columns
        val ids = rel.ids.array()
        val outer = b.copyOf()
        val matched = split.info.bodyMatched
        val outerMatched = matched.copyOf()
        val outerResults = HashMap(aggResults)
        parallelism.splits++

        /** Matches candidates [first] until [end] on this thread, as on one thread. */
        fun sequentially(first: Int, end: Int) {
            System.arraycopy(outer, 0, b, 0, b.size)
            System.arraycopy(outerMatched, 0, matched, 0, matched.size)
            this.split = null
            try {
                if (hits == null) {
                    matchCandidates(s, columns, ids, from + first, from + end, null, 0, 0, ops, b, leaf)
                } else {
                    matchCandidates(s, columns, ids, from, until, hits, first, end, ops, b, leaf)
                }
            } finally {
                this.split = split
            }
        }

        fun unprofitable() {
            split.unprofitable = true
            unprofitable += ops
        }

        // The candidates before this one are grounded.
        var handled = 0
        if (parallelism.adaptive && !split.whole && !split.sampled) {
            // Ground the first part here. If the join yields an instance for nearly every candidate, the
            // instances (which the other threads cannot help with) are most of the work, and a split
            // would gain nothing. Deciding that before any part runs on another thread also keeps this
            // thread as fast as on one: in a fresh JVM, parts run elsewhere made it slower.
            split.sampled = true
            val visited = visits
            val instances = emitted
            sequentially(0, perPart)
            handled = perPart
            split.visits += visits - visited
            split.instances += emitted - instances
            if (split.instances * MIN_VISITS_PER_INSTANCE > split.visits) unprofitable()
        }
        // Rounds of parts of the same size. A part that ends early ends its round: the other parts are
        // stopped, so that they hold no memory while this thread grounds the rest of that part. If the
        // part had too many instances or rules to hold, smaller parts follow.
        var size = perPart
        while (handled < candidates && !split.unprofitable) {
            val start = handled
            val chunk = maxOf(1, size / CHUNKS_PER_PART)
            val memory = AtomicLong()
            var incomplete: Part? = null
            tasks!!.forEachInOrder(
                ((candidates.toLong() - start + size - 1) / size).toInt(),
                compute = { part, batch ->
                    val first = start + part * size
                    val end = minOf(first.toLong() + size, candidates.toLong()).toInt()
                    try {
                        val worker = idle.poll() ?: Grounder(raise, this, parallelism)
                        val result = worker.runPart(split, s.position, outer, outerMatched, outerResults, batch, memory, first, end, chunk) { op, steps, bindings, lo, hi, action ->
                            if (hits == null) {
                                worker.matchCandidates(op, columns, ids, from + lo, from + hi, null, 0, 0, steps, bindings, action)
                            } else {
                                worker.matchCandidates(op, columns, ids, from, until, hits, lo, hi, steps, bindings, action)
                            }
                        }
                        // A grounder that ended early may have bindings left: it is not used again.
                        if (result.done == result.end) idle += worker
                        result
                    } catch (e: Throwable) {
                        if (e is AssertionError) throw e
                        // No grounder for the part (out of memory, say): this thread grounds it.
                        Part(emptyArray(), IntArray(0), 0, emptyList(), emptyList(), false, first, first, end, true, null, 0, 0, 0)
                    }
                },
                consume = { part ->
                    memory.addAndGet(-part.words)
                    val began = System.nanoTime()
                    for (i in 0 until part.instances) {
                        System.arraycopy(part.bindings, i * b.size, b, 0, b.size)
                        System.arraycopy(part.matched, i * matched.size, matched, 0, matched.size)
                        execute(ops, split.cut, b, leaf)
                    }
                    for (r in part.rules) addRule(r)
                    groundWeak += part.weak
                    if (part.inconsistent) inconsistent = true
                    split.ownNanos += System.nanoTime() - began
                    split.otherNanos += part.nanos
                    split.parts++
                    split.visits += part.visits
                    split.instances += part.instances
                    part.bug?.let { throw it }
                    handled = part.done
                    when {
                        part.done < part.end -> {
                            incomplete = part
                            false
                        }
                        // Go on while the other threads do at least as much of the work as this thread
                        // (whose share a split cannot speed up, and makes more costly), and the join
                        // of a rule with a head yields few instances for the candidates it visits (the
                        // first part may have come from a sparse region), once that is known from
                        // several parts.
                        parallelism.adaptive && split.parts >= 2 * parallelism.threads &&
                            (split.otherNanos < MIN_OTHER_SHARE * split.ownNanos || split.instances * MIN_VISITS_PER_INSTANCE > split.visits) -> {
                            unprofitable()
                            false
                        }
                        else -> true
                    }
                },
            )
            val part = incomplete ?: continue
            parallelism.incompleteParts++
            if (part.failed) parallelism.failedParts++
            sequentially(part.done, part.end)
            handled = part.end
            // A part that failed ends the split, and so does one of a single candidate too large to hold.
            if (part.failed || parallelism.adaptive && size == 1) {
                unprofitable()
            } else if (parallelism.adaptive) {
                // Half of what fitted, or of a chunk if not even that did.
                val fitted = if (part.done > part.first) part.done - part.first else maxOf(1, size / CHUNKS_PER_PART)
                size = maxOf(1, minOf(size - 1, fitted / 2))
            }
        }
        if (handled < candidates) sequentially(handled, candidates)
        System.arraycopy(outer, 0, b, 0, b.size)
        return true
    }

    /**
     * Grounds candidates [first] until [end] of a split rule, on a grounder of its own: [match] matches
     * the candidates [first] until [end] at step [at], given the bindings, matched atoms and aggregates
     * of the steps before it. The part ends early, after a complete chunk of [chunk] candidates, once it
     * would hold more than its budget or the parts of its round more than theirs ([memory] holds what
     * they hold), when grounding fails (also when compiling the plan overflows the stack), or once its
     * [batch] is stopped.
     */
    private inline fun runPart(
        split: Split,
        at: Int,
        outer: Bindings,
        outerMatched: IntArray,
        outerResults: Map<Int, AggResult>,
        batch: OrderedTasks.Batch,
        memory: AtomicLong,
        first: Int,
        end: Int,
        chunk: Int,
        match: (MatchOp, Array<Op>, Bindings, Int, Int, (Bindings) -> Unit) -> Unit,
    ): Part {
        val start = System.nanoTime()
        val visited = visits
        // Sets: a constraint often has instances that give the same ground rule.
        val rules = LinkedHashSet<GRule>()
        val weak = LinkedHashSet<GWeak>()
        groundRules = rules
        groundWeak = weak
        inconsistent = false
        this.batch = batch
        this.memory = memory
        partWords = 0
        var buffer: PartBuffer? = null
        // What the complete chunks found.
        var done = first
        var doneInstances = 0
        var doneRules = 0
        var doneWeak = 0
        var doneInconsistent = false
        var doneWords = 0L
        var failed = false
        var bug: Throwable? = null
        try {
            val plan = splitPlans.getOrPut(split.info to split.deltaIndex) {
                val matched = IntArray(outerMatched.size)
                val compiled = compilePlan(split.info, split.info.plan(split.deltaIndex), emptySet(), matched)
                val emitter = if (split.whole) Emitter(split.info, compiled.bound, matched) else null
                SplitPlan(compiled.ops.copyOf(split.cut).requireNoNulls(), emitter, matched)
            }
            // The calling thread looked up the relations of the matches before the cut, and their indexes,
            // before the parts started: later on, new ones may be added. (Matches inside the aggregates of a
            // constraint look up theirs here, when all atoms are known: see [Relation.index].)
            for ((i, op) in plan.ops.withIndex()) if (op is MatchOp) {
                val resolved = split.ops[i] as MatchOp
                op.relation = resolved.relation
                op.index = resolved.index
            }
            val b = outer.copyOf()
            val matched = plan.matched
            System.arraycopy(outerMatched, 0, matched, 0, matched.size)
            aggResults.clear()
            aggResults += outerResults
            buffer = if (split.whole) null else PartBuffer(b.size, matched, ::charge)
            val action = Leaf(plan.emitter, buffer)
            while (done < end) {
                val next = if (end - done > chunk) done + chunk else end
                match(plan.ops[at] as MatchOp, plan.ops, b, done, next, action)
                done = next
                doneInstances = buffer?.instances ?: 0
                doneRules = rules.size
                doneWeak = weak.size
                doneInconsistent = inconsistent
                doneWords = partWords
            }
        } catch (e: Throwable) {
            when (e) {
                is EndPart -> {}
                is AssertionError -> bug = e
                // Errors, also a stack overflow on a thread with a smaller stack: the calling thread grounds
                // these candidates again.
                else -> failed = true
            }
        } finally {
            this.batch = null
            this.memory = null
            // What the part found after its last complete chunk is dropped.
            memory.addAndGet(doneWords - partWords)
        }
        return Part(
            buffer?.bindings ?: emptyArray(), buffer?.atoms ?: IntArray(0), doneInstances,
            if (rules.size == doneRules) rules else rules.take(doneRules),
            if (weak.size == doneWeak) weak else weak.take(doneWeak),
            doneInconsistent, first, done, end, failed, bug, System.nanoTime() - start, doneWords, visits - visited,
        )
    }

    // ---- emission ----------------------------------------------------------------------------

    private fun emit(em: Emitter, b: Bindings) {
        if (groundComponents.isNotEmpty() && em.encodes) instanceHeads = headAtoms(em, b)
        val body = groundBody(em.body, b) ?: return
        if (possibleOnly) return emitPossible(em, b)
        if (probing) return probe(em, b, body)
        when (val st = em.statement) {
            is WeakConstraint -> {
                // Undefined arithmetic (division by zero) drops the instance, as in rules; a defined
                // weight or level that is not an integer is an error.
                val weight = (em.weight!!.eval(b) ?: return) as? Term.Num
                    ?: raise.raise(KaspError.GroundingError("weight of weak constraint is not an integer: ${em.text}"))
                val level = (em.level!!.eval(b) ?: return) as? Term.Num
                    ?: raise.raise(KaspError.GroundingError("level of weak constraint is not an integer: ${em.text}"))
                val key = em.terms.map { it.eval(b) ?: return }
                addWeak(GWeak(body, weight.value, level.value, key))
            }
            is Rule -> if (em.external is Some) emitExternal(em.external.value, em, body, b) else when (st.head) {
                null -> if (body.isEmpty) inconsistent = true else addRule(GRule(HeadKind.CONSTRAINT, emptyList(), body))
                is Disjunction -> emitDisjunction(em, body, b)
                is Choice -> emitChoice(em, body, b)
            }
            is ShowDirective -> Unit
        }
    }

    /**
     * Records an instance of an `#external` declaration whose [conditions] are not certainly false.
     * The atom becomes possible (whatever the value: gringo puts it in the domain) but never certain:
     * a rule may still define it, and the conditions may still turn out false (see [keepExternals]).
     */
    private fun emitExternal(declaration: External, em: Emitter, conditions: GBody, b: Bindings) {
        for (g in em.heads.flatMap { expand(em, it, b) }) externals += ExternalInstance(addPossible(g), declaration, conditions)
    }

    /**
     * Records the positive dependencies of an instance being probed (see [groundComponent]): those
     * of the rules [emit] would add for it. An atom of a disjunctive head depends on the [body]. A
     * choice element `{p : c}` is emitted as `{p} :- body, c`, which for stability is the rule
     * `p :- body, c, not not p` (Ferraris): its atom depends positively on the body and on the
     * positive atoms of its own condition, not on those of the other elements.
     */
    private fun probe(em: Emitter, b: Bindings, body: GBody) {
        val edges = dependencies!!
        addDependencies(edges, em.heads.flatMap { h -> h.expand(b).map(::intern) }, body)
        for (e in em.choices) {
            execute(e.ops, 0, b) { bb ->
                val condition = groundBody(e.condition, bb) ?: return@execute
                addDependencies(edges, e.atom.expand(bb).map(::intern), body + condition)
            }
        }
    }

    /** The ids of the head atoms of an instance: those of a choice whose conditions are not certainly false. */
    private fun headAtoms(em: Emitter, b: Bindings): List<Int> = buildList {
        for (h in em.heads) for (g in h.expand(b)) add(intern(g))
        for (e in em.choices) {
            execute(e.ops, 0, b) { bb ->
                if (groundBody(e.condition, bb) != null) for (g in e.atom.expand(bb)) add(intern(g))
            }
        }
    }

    /** Makes the head atoms of an instance possible, without emitting a rule (see [groundComponent]). */
    private fun emitPossible(em: Emitter, b: Bindings) {
        for (h in em.heads) for (g in expand(em, h, b)) addPossible(g)
        for (e in em.choices) {
            execute(e.ops, 0, b) { bb ->
                if (groundBody(e.condition, bb) != null) for (g in expand(em, e.atom, bb)) addPossible(g)
            }
        }
    }

    /**
     * The ground atoms of [atom] in the head of [em]'s rule. With [definitions], they count as work, unless
     * the rule has no body (the solver's grounding has the same atoms then, however many they are).
     */
    private fun expand(em: Emitter, atom: CompiledAtom, b: Bindings): List<Atom> {
        if (definitions && em.body.literals.isNotEmpty()) spend(saturatedProduct(WORK_PER_HEAD, atom.count(b)))
        return atom.expand(b)
    }

    private fun emitDisjunction(em: Emitter, body: GBody, b: Bindings) {
        val atoms = em.heads
        if (atoms.size == 1) {
            for (g in expand(em, atoms.single(), b)) addNormal(g, body)
            return
        }
        val heads = atoms.flatMap { expand(em, it, b) }.distinct()
        if (heads.isEmpty()) return
        if (heads.size == 1) {
            addNormal(heads.single(), body); return
        }
        val ids = heads.map { intern(it) }
        if (ids.any { certain[it] }) return
        heads.forEach { addPossible(it) }
        addRule(GRule(HeadKind.DISJUNCTIVE, ids.sorted(), body))
    }

    private fun addNormal(atom: Atom, body: GBody) {
        if (body.isEmpty) {
            certain.set(addPossible(atom))
        } else {
            val id = intern(atom)
            if (certain[id]) return
            addPossible(atom)
            addRule(GRule(HeadKind.DISJUNCTIVE, listOf(id), body))
        }
    }

    private fun emitChoice(em: Emitter, body: GBody, b: Bindings) {
        for (e in em.choices) {
            execute(e.ops, 0, b) { bb ->
                val cond = groundBody(e.condition, bb) ?: return@execute
                val full = body + cond
                for (g in expand(em, e.atom, bb)) {
                    val id = intern(g)
                    if (certain[id]) continue
                    addPossible(g)
                    addRule(GRule(HeadKind.CHOICE, listOf(id), full))
                }
            }
        }
    }

    /** Grounds and simplifies a conjunction; `null` means it is certainly false. */
    private fun groundBody(body: CompiledBody, b: Bindings): GBody? {
        val pos = ArrayList<Int>()
        val neg = ArrayList<Int>()
        val aggs = ArrayList<GAggLit>()
        for (l in body.literals) {
            when (l) {
                is AtomLit -> if (!l.negated) {
                    // The atom of a positive literal is the one its match found.
                    var id = l.matched?.get(l.index) ?: -1
                    if (id < 0) id = atomIds[l.atom.instantiate(b) ?: return null] ?: return null
                    if (!certain[id]) pos += id
                } else {
                    val g = l.atom.instantiate(b) ?: return null
                    val id = atomIds[g]
                    if (id != null && certain[id]) return null
                    if ((id == null || !possible[id]) && isComplete(l.atom.signature)) continue
                    neg += intern(g)
                }
                is AggLit -> {
                    val assigned = aggResults[l.index]
                    // While the component is grounded, a recursive aggregate may still gain elements.
                    if (possibleOnly && l.deferred && assigned == null) {
                        if (prunesDeferred && !l.negated && pruningWork < PRUNING_BUDGET) {
                            val agg = l.aggregate
                            val guards = guardsOf(agg, b) ?: return null
                            val elements = groundAggregateElements(agg, b)
                            pruningWork += elements.size + 1
                            if (cannotHold(agg.function, elements, guards)) return null
                        }
                        continue
                    }
                    val result = assigned ?: (memoized(l.globalSlots, l.index, b) { evaluate(l, b)?.let(::memoizable) ?: Dropped } as? AggResult ?: return null)
                    when (result) {
                        AggResult.True -> if (l.negated) return null
                        AggResult.False -> if (!l.negated) return null
                        is AggResult.Keep -> if (l.encoded && !possibleOnly && !probing && isRecursive(result.aggregate)) {
                            val encoding = recursiveAggregates.encode(result.aggregate, l.text) ?: return null
                            pos += encoding.atoms
                            encoding.rest.onSome { aggs += GAggLit(it, false) }
                        } else {
                            aggs += GAggLit(result.aggregate, l.negated)
                        }
                        AggResult.Undecided -> {}
                    }
                }
            }
        }
        // While a component is grounded, [emit] only asks whether the body may hold: comparing the
        // aggregates, whose elements may be many, would only cost time.
        return GBody(sortedDistinct(pos), sortedDistinct(neg), if (aggs.size < 2 || possibleOnly) aggs else aggs.distinct())
    }

    /** The aggregate of [l] for [b], with complete elements; null if the instance is dropped. */
    private fun evaluate(l: AggLit, b: Bindings): AggResult? {
        val agg = l.aggregate
        val elements = groundAggregateElements(agg, b)
        val guards = guardsOf(agg, b) ?: return null
        val result = decide(agg.function, elements, guards, rangeIfUsed(agg.function, elements))
        // Its elements are complete (it is not recursive, or the component is): one that cannot hold
        // never will (see [prunesDeferred]).
        if (prunesDeferred && !l.negated && result is AggResult.Keep) {
            val g = result.aggregate
            if (cannotHold(g.function, g.elements, g.guards)) return null
        }
        return result
    }

    /**
     * The elements of [ids], sorted and without duplicates, in [ids] itself. Without allocating: the
     * bodies of most instances are empty or short, and when the JIT compiler did not inline
     * `distinct().sorted()` into the code around it, the sets that it allocated made grounding slower.
     */
    private fun sortedDistinct(ids: ArrayList<Int>): List<Int> {
        if (ids.size < 2) return ids
        ids.sort()
        var n = 1
        for (i in 1 until ids.size) if (ids[i] != ids[n - 1]) ids[n++] = ids[i]
        while (ids.size > n) ids.removeLast()
        return ids
    }

    // ==========================================================================================
    // Aggregates
    // ==========================================================================================

    /** Whether a positive atom of [aggregate]'s elements is in the ground component of a head atom of the instance. */
    private fun isRecursive(aggregate: GAggregate): Boolean {
        val heads = instanceHeads.mapNotNullTo(HashSet()) { groundComponents[it] }
        return aggregate.elements.any { e -> e.pos.any { groundComponents[it] in heads } }
    }

    private sealed interface AggResult {
        data object True : AggResult
        data object False : AggResult
        data class Keep(val aggregate: GAggregate) : AggResult

        /** As [Keep], of an aggregate that is not needed: see [memoizable]. */
        data object Undecided : AggResult
    }

    private fun groundAggregateElements(agg: CompiledAggregate, b: Bindings): List<GAggElement> {
        val out = LinkedHashSet<GAggElement>()
        for (e in agg.elements) {
            execute(e.ops, 0, b) { bb ->
                val tuple = e.terms.map { it.eval(bb) ?: return@execute }
                val cond = groundBody(e.condition, bb) ?: return@execute
                out += GAggElement(tuple, cond.pos, cond.neg)
                spend(WORK_PER_ELEMENT)
            }
        }
        val usable = when (agg.function) {
            AggFunction.COUNT -> out.toList()
            AggFunction.SUM -> out.filter { it.tuple.firstOrNull() is Term.Num }
            // A weight equal to the value without elements (#sup for #min, #inf for #max) changes nothing.
            AggFunction.MIN, AggFunction.MAX -> extremeOf(agg.function, emptyList()).let { empty ->
                out.filter { it.tuple.isNotEmpty() && it.tuple.first() != empty }
            }
        }
        return usable
    }

    /** Evaluates the guards as `AGG op value`; `null` if a guard term is undefined. */
    private fun guardsOf(agg: CompiledAggregate, b: Bindings): List<GGuard>? {
        val out = ArrayList<GGuard>(agg.guards.size)
        for ((op, term) in agg.guards) out += GGuard(op, term.eval(b) ?: return null)
        return out
    }

    /** The value of an aggregate whose [elements] all hold: their tuples are distinct, since the elements are. */
    private fun exactValue(fn: AggFunction, elements: List<GAggElement>): Term {
        val distinct = elements.map { it.tuple }
        return when (fn) {
            AggFunction.COUNT -> Term.Num(distinct.size.toLong())
            AggFunction.SUM -> Term.Num(distinct.sumOf { (it.first() as Term.Num).value })
            AggFunction.MIN, AggFunction.MAX -> extremeOf(fn, distinct)
        }
    }

    /** The range that [decide] needs; it is the same for all values of an assignment. */
    private fun rangeIfUsed(fn: AggFunction, elements: List<GAggElement>): AggRange? =
        if (definitions) rangeOf(fn, elements) { it.isUnconditional } else null

    /** Whether the aggregate is certainly true or false: with [definitions], if its [range] tells (see [ExternalDecisions]). */
    private fun decide(fn: AggFunction, elements: List<GAggElement>, guards: List<GGuard>, range: AggRange?): AggResult {
        if (range != null) {
            return range.satisfies(guards)
                .fold({ AggResult.Keep(GAggregate(fn, elements, guards)) }) { if (it) AggResult.True else AggResult.False }
        }
        val effective = ArrayList<GGuard>()
        for (g in guards) {
            if (g.value !is Term.Num && (fn == AggFunction.COUNT || fn == AggFunction.SUM)) {
                // The aggregate value is an integer; its order w.r.t. a non-integer is fixed.
                if (!g.op.holds(TermOrder.compare(Term.Num(0), g.value))) return AggResult.False
                continue
            }
            effective += g
        }
        if (elements.all { it.isUnconditional }) {
            val value = exactValue(fn, elements)
            return if (effective.all { it.op.holds(TermOrder.compare(value, it.value)) }) AggResult.True else AggResult.False
        }
        if (effective.isEmpty()) return AggResult.True
        return AggResult.Keep(GAggregate(fn, elements, effective))
    }

    /**
     * The range of an aggregate: the least and the greatest value it can take if its [elements] may hold,
     * and those for which [isCertain] must.
     */
    private inline fun rangeOf(fn: AggFunction, elements: List<GAggElement>, isCertain: (GAggElement) -> Boolean): AggRange {
        val range = AggRange(fn)
        for (e in elements) range.add(e.tuple, isCertain(e))
        return range
    }

    /** See [rangeOf]: the range for the elements [add]ed so far. */
    private class AggRange(private val fn: AggFunction) {
        private sealed interface Value {
            data class Numeric(val value: BigInteger) : Value
            data class TermValue(val value: Term) : Value
        }

        private var least: Value = when (fn) {
            AggFunction.COUNT, AggFunction.SUM -> Value.Numeric(BigInteger.ZERO)
            AggFunction.MIN, AggFunction.MAX -> value(extremeOf(fn, emptyList()))
        }
        private var greatest: Value = least

        /** For #count and #sum, which count a tuple once: the tuples added, and whether each is certain. */
        private val tuples = HashMap<List<Term>, Boolean>()

        /** Adds an element with this [tuple], which may hold, or must if [certain]; returns whether the range is another now. */
        fun add(tuple: List<Term>, certain: Boolean): Boolean {
            val low: Value
            val high: Value
            when (fn) {
                AggFunction.COUNT, AggFunction.SUM -> {
                    val known = tuples[tuple]
                    if (known == true || known == certain) return false
                    tuples[tuple] = certain
                    // An uncertain tuple adds its weight or nothing; one that was uncertain adds its weight now.
                    val weight = if (fn == AggFunction.COUNT) BigInteger.ONE else BigInteger.valueOf((tuple.first() as Term.Num).value)
                    val less = weight.min(BigInteger.ZERO)
                    val more = weight.max(BigInteger.ZERO)
                    val oldLow = if (known == null) BigInteger.ZERO else if (known) weight else less
                    val oldHigh = if (known == null) BigInteger.ZERO else if (known) weight else more
                    val newLow = if (certain) weight else less
                    val newHigh = if (certain) weight else more
                    low = Value.Numeric((least as Value.Numeric).value + newLow - oldLow)
                    high = Value.Numeric((greatest as Value.Numeric).value + newHigh - oldHigh)
                }
                AggFunction.MIN, AggFunction.MAX -> {
                    val weight = value(tuple.first())
                    val beyond = if (fn == AggFunction.MIN) CmpOp.LT else CmpOp.GT
                    fun extreme(t: Value) = if (beyond.holds(compare(weight, t))) weight else t
                    low = if (fn == AggFunction.MIN || certain) extreme(least) else least
                    high = if (fn == AggFunction.MAX || certain) extreme(greatest) else greatest
                }
            }
            if (low == least && high == greatest) return false
            least = low
            greatest = high
            return true
        }

        /**
         * Whether the [guards] hold for every value of the range (true), for none (false), or neither. They
         * are one condition, as in gringo: `1 < #count{...} < 1` does not hold for any value. Like
         * gringo, this does not ask whether the aggregate can take a value between the two
         * (`#sum{2 : a; 4 : b} = 3`), so that the answer is easy to tell from the program; [mayHold] asks more.
         */
        fun satisfies(guards: List<GGuard>): Option<Boolean> {
            // The part of the range that satisfies the guards other than !=.
            var low = least
            var high = greatest
            var lowOpen = false
            var highOpen = false
            var all = true
            for (g in guards) {
                val value = value(g.value)
                if (g.op == CmpOp.GT || g.op == CmpOp.GE || g.op == CmpOp.EQ) {
                    val c = compare(value, low)
                    if (c > 0 || c == 0 && g.op == CmpOp.GT && !lowOpen) {
                        all = false
                        low = value
                        lowOpen = g.op == CmpOp.GT
                    }
                }
                if (g.op == CmpOp.LT || g.op == CmpOp.LE || g.op == CmpOp.EQ) {
                    val c = compare(value, high)
                    if (c < 0 || c == 0 && g.op == CmpOp.LT && !highOpen) {
                        all = false
                        high = value
                        highOpen = g.op == CmpOp.LT
                    }
                }
            }
            val width = compare(high, low)
            if (width < 0 || width == 0 && (lowOpen || highOpen)) return Some(false)
            for (g in guards) if (g.op == CmpOp.NE) {
                val value = value(g.value)
                val fromLow = compare(value, low)
                val fromHigh = compare(value, high)
                if (width == 0 && fromLow == 0) return Some(false)
                if (fromLow >= 0 && fromHigh <= 0) all = false
            }
            return if (all) Some(true) else None
        }

        private fun value(term: Term): Value = when (term) {
            is Term.Num -> Value.Numeric(BigInteger.valueOf(term.value))
            else -> Value.TermValue(term)
        }

        private fun compare(left: Value, right: Value): Int = when {
            left is Value.Numeric && right is Value.Numeric -> left.value.compareTo(right.value)
            left is Value.Numeric && right is Value.TermValue -> compareNumberToTerm(left.value, right.value)
            left is Value.TermValue && right is Value.Numeric -> -compareNumberToTerm(right.value, left.value)
            left is Value.TermValue && right is Value.TermValue -> TermOrder.compare(left.value, right.value)
            else -> error("unreachable")
        }

        private fun compareNumberToTerm(number: BigInteger, term: Term): Int =
            if (term is Term.Num) number.compareTo(BigInteger.valueOf(term.value))
            else TermOrder.compare(Term.Num(0), term)
    }

    /** Whether an instance with this aggregate is dropped (see [prunesDeferred]). */
    private fun cannotHold(fn: AggFunction, elements: List<GAggElement>, guards: List<GGuard>): Boolean =
        if (definitions) {
            rangeOf(fn, elements) { it.isUnconditional }.satisfies(guards) == Some(false)
        } else {
            !mayHold(fn, elements, guards)
        }

    /**
     * Whether some value that the aggregate may take, given which of its [elements] are certain,
     * satisfies each of the [guards]: false only if none can, so that no instance whose aggregate
     * may hold is dropped. A #count or #sum is between the value of its certain tuples and that of
     * these with all the uncertain negative weights or all the positive ones (each guard is checked
     * against that range on its own); a #min or #max is one of its [extremeValues].
     */
    private fun mayHold(fn: AggFunction, elements: List<GAggElement>, guards: List<GGuard>): Boolean {
        val byTuple = elements.groupBy { it.tuple }
        val certainTuples = byTuple.filterValues { es -> es.any { it.isUnconditional } }.keys
        val uncertainTuples = byTuple.keys - certainTuples
        fun w(t: List<Term>) = (t.first() as Term.Num).value
        fun between(low: Long, high: Long) = guards.all { g ->
            val v = g.value
            if (v !is Term.Num) return@all g.op.holds(TermOrder.compare(Term.Num(low), v)) // the same for every integer
            when (g.op) {
                CmpOp.EQ -> v.value in low..high
                CmpOp.NE -> low != high || low != v.value
                CmpOp.LT -> low < v.value
                CmpOp.LE -> low <= v.value
                CmpOp.GT -> high > v.value
                CmpOp.GE -> high >= v.value
            }
        }
        return when (fn) {
            AggFunction.COUNT -> between(certainTuples.size.toLong(), byTuple.size.toLong())
            AggFunction.SUM -> {
                val certain = certainTuples.sumOf(::w)
                between(certain + uncertainTuples.sumOf { minOf(w(it), 0) }, certain + uncertainTuples.sumOf { maxOf(w(it), 0) })
            }
            AggFunction.MIN, AggFunction.MAX -> extremeValues(fn, certainTuples, uncertainTuples).any { v ->
                guards.all { g -> g.op.holds(TermOrder.compare(v, g.value)) }
            }
        }
    }

    /**
     * The values a #min or #max may take: the weight of an uncertain tuple below the least weight
     * of the certain ones (above the greatest, for #max), or that weight (#sup or #inf if there is none).
     */
    private fun extremeValues(fn: AggFunction, certainTuples: Set<List<Term>>, uncertainTuples: Set<List<Term>>): List<Term> {
        val certain = extremeOf(fn, certainTuples)
        val beyond = if (fn == AggFunction.MIN) CmpOp.LT else CmpOp.GT
        val values = uncertainTuples.map { it.first() }.filter { beyond.holds(TermOrder.compare(it, certain)) }
        return values.toSortedSet(TermOrder).toList() + certain
    }

    private fun tooManyValues(fn: AggFunction): Nothing =
        raise.raise(KaspError.GroundingError("too many possible values for ${fn.symbol} assignment"))

    private fun candidateValues(fn: AggFunction, elements: List<GAggElement>): List<Term> {
        if (elements.all { it.isUnconditional }) return listOf(exactValue(fn, elements))
        val byTuple = elements.groupBy { it.tuple }
        val certainTuples = byTuple.filterValues { es -> es.any { it.isUnconditional } }.keys
        val uncertainTuples = byTuple.keys - certainTuples
        fun w(t: List<Term>) = (t.first() as Term.Num).value
        return when (fn) {
            AggFunction.COUNT -> {
                if (uncertainTuples.size >= MAX_EXTREME_VALUES) tooManyValues(fn)
                (certainTuples.size..byTuple.size).map { Term.Num(it.toLong()) }
            }
            AggFunction.SUM -> {
                var sums = hashSetOf(certainTuples.sumOf { w(it) })
                for (t in uncertainTuples) {
                    val next = HashSet<Long>(sums)
                    spend(WORK_PER_VALUE * sums.size)
                    for (s in sums) next += s + w(t)
                    sums = next
                    if (sums.size > MAX_AGGREGATE_VALUES) tooManyValues(fn)
                }
                sums.sorted().map(Term::Num)
            }
            AggFunction.MIN, AggFunction.MAX ->
                extremeValues(fn, certainTuples, uncertainTuples).also { if (it.size > MAX_EXTREME_VALUES) tooManyValues(fn) }
        }
    }

    // ==========================================================================================
    // Finalisation
    // ==========================================================================================

    private fun finish(shows: List<ShowDirective>): GroundProgram {
        keepExternals()
        // Atoms that never became possible are false: drop them from negative literals and
        // compact the atom table to the possible atoms only.
        val newId = IntArray(atomList.size) { -1 }
        val atoms = ArrayList<Atom>()
        val facts = BitSet()
        for (id in atomList.indices) if (possible[id]) {
            newId[id] = atoms.size
            if (certain[id]) facts.set(atoms.size)
            atoms += atomList[id]
        }
        fun ids(xs: List<Int>) = xs.map { newId[it] }
        fun negs(xs: List<Int>) = xs.filter { possible[it] }.map { newId[it] }
        fun body(bd: GBody) = GBody(
            ids(bd.pos),
            negs(bd.neg),
            bd.aggs.map { a ->
                GAggLit(
                    a.aggregate.copy(elements = a.aggregate.elements.map { e -> GAggElement(e.tuple, ids(e.pos), negs(e.neg)) }),
                    a.negated,
                )
            },
        )
        // Facts derived after a rule was recorded make some rules redundant or simplify them.
        val rules = distinctInParallel(groundRules) { r ->
            if (r.kind != HeadKind.CONSTRAINT && r.head.any { certain[it] }) null
            else simplified(r.body)?.let { GRule(r.kind, ids(r.head), body(it)) }
        }
        val weak = groundWeak.mapNotNull { w -> simplified(w.body)?.let { w.copy(body = body(it)) } }.distinct()
        val certainOut = BooleanArray(atoms.size) { facts[it] }

        val showAll = shows.isEmpty()
        val shownSignatures = shows.mapNotNull { it.signature }.toSet()
        val shown = BooleanArray(atoms.size) { i ->
            val a = atoms[i]
            !a.predicate.startsWith(AUX_PREFIX) && (showAll || a.signature in shownSignatures)
        }
        return GroundProgram(atoms, certainOut, shown, rules, weak, inconsistent)
    }

    /** Gives the external atoms their values: `true` makes an atom a fact, `free` a choice. */
    private fun keepExternals() {
        val values = decisions.fold({ decideExternals() }) { d -> d.values.mapKeys { (atom, _) -> intern(atom) } }
        for ((atom, value) in values) when (value) {
            "true" -> certain.set(atom)
            "free" -> groundRules += GRule(HeadKind.CHOICE, listOf(atom), GBody.EMPTY)
        }
    }

    /**
     * The external atoms and their values, much as in clingo. The conditions of a declaration only
     * select atoms: an instance selects its atom unless its conditions are false. An atom that a
     * ground rule defines is not external: its value is dropped. Otherwise the atom gets the value of
     * the first declaration (in program order) that selects it, or `false` if one of them releases it.
     *
     * A rule defines the atoms of its head that do not occur in its body, unless it is dropped, as
     * gringo and clasp drop rules: its body is false, or contradictory (`a, not a`), or it is a
     * tautology (a head atom occurs positively in the body), or it is a disjunction with a true atom.
     * Whether a body is false is decided with the well-founded model of the ground program (see
     * [Bounds]): more precisely than the grounder above, whose dependencies are between predicates,
     * and in rare programs more precisely than gringo, which decides it while grounding. The ground
     * program is not the solver's if that could depend on its pruning, unless it is too large without the
     * pruning (see [ExternalDecisions]); only the solver's has auxiliary atoms, for encoded aggregates.
     */
    private fun decideExternals(): Map<Int, String> {
        if (externals.isEmpty() || cone.isEmpty()) return emptyMap()
        val rules = groundRules.filter { r -> r.head.any { atomList[it].signature in cone || atomList[it].predicate.startsWith(AUX_PREFIX) } }
        val bounds = Bounds(rules)
        val defined = BitSet()
        defined.or(certain)
        for (r in rules) {
            if (!bounds.mayHold(r.body)) continue
            if (r.kind == HeadKind.DISJUNCTIVE && r.head.size > 1 && r.head.any { bounds.isTrue(it) }) continue
            if (r.body.pos.any { it in r.body.neg } || r.head.any { it in r.body.pos }) continue
            for (h in r.head) if (h !in r.body.neg) defined.set(h)
        }
        return externals.filter { bounds.mayHold(it.conditions) && !defined[it.atom] }.groupBy { it.atom }.mapValues { (_, instances) ->
            if (instances.any { it.declaration.value == "release" }) "false" else instances.minBy { it.declaration.order }.declaration.value
        }
    }

    /**
     * Bounds on the atoms that the ground rules [groundRules] define: those that are certainly true and
     * those that may be true, by an alternating fixpoint (as for the well-founded model), with
     * external atoms possible but never true (their values are not known while grounding). An
     * aggregate is true or false if that follows from its range (see [AggRange]).
     */
    private inner class Bounds(groundRules: List<GRule>) {
        private val atLeast = BitSet()
        private val atMost = BitSet()

        init {
            val rules = groundRules + externals.map { GRule(HeadKind.CHOICE, listOf(it.atom), it.conditions) }
            atLeast.or(certain)
            atMost.set(0, atomList.size)

            // Dependencies point from a head to the atoms its body needs, so process their SCCs
            // in reverse topological order: an acyclic chain is solved one component at a time.
            val (componentOf, components) = dependencyComponents(rules)
            val byComponent = Array(components.size) { ArrayList<GRule>() }
            for (r in rules) if (r.head.isNotEmpty()) byComponent[componentOf[r.head.first()]] += r
            val normal = groundRules.filter { it.kind == HeadKind.DISJUNCTIVE && it.head.size == 1 }
            val normalByComponent = Array(components.size) { ArrayList<GRule>() }
            for (r in normal) normalByComponent[componentOf[r.head.single()]] += r

            for (id in components.indices.reversed()) {
                val atoms = components[id]
                val localRules = byComponent[id]
                val localNormal = normalByComponent[id]
                while (true) {
                    val most = derive(
                        localRules.filter { r -> r.body.neg.none { atLeast[it] } },
                        possibly = true,
                        seed(atMost, atoms),
                    )
                    val least = derive(
                        localNormal.filter { r -> r.body.neg.none { most[it] } },
                        possibly = false,
                        seed(atLeast, atoms),
                    )
                    var changed = false
                    for (atom in atoms) {
                        if (atMost[atom] && !most[atom]) {
                            atMost.clear(atom)
                            changed = true
                        }
                        if (!atLeast[atom] && least[atom]) {
                            atLeast.set(atom)
                            changed = true
                        }
                    }
                    if (!changed) break
                }
            }
        }

        /** Strongly connected components of the ground atom dependency graph, in source-first order. */
        private fun dependencyComponents(rules: List<GRule>): Pair<IntArray, Array<IntArray>> {
            val size = atomList.size
            val edges = Array(size) { ArrayList<Int>() }
            val reverse = Array(size) { ArrayList<Int>() }
            fun edge(from: Int, to: Int) {
                spend(WORK_PER_HEAD)
                edges[from] += to
                reverse[to] += from
            }
            for (r in rules) if (r.head.isNotEmpty()) {
                val body = HashSet<Int>()
                body.addAll(r.body.pos)
                body.addAll(r.body.neg)
                for (literal in r.body.aggs) for (element in literal.aggregate.elements) {
                    body.addAll(element.pos)
                    body.addAll(element.neg)
                }
                for (head in r.head) {
                    body.forEach { edge(head, it) }
                    r.head.forEach { other -> if (other != head) edge(head, other) }
                }
            }

            val seen = BooleanArray(size)
            val next = IntArray(size)
            val order = ArrayList<Int>(size)
            val todo = ArrayDeque<Int>()
            for (start in 0 until size) if (!seen[start]) {
                seen[start] = true
                todo.addLast(start)
                while (todo.isNotEmpty()) {
                    val atom = todo.last()
                    if (next[atom] < edges[atom].size) {
                        val dependency = edges[atom][next[atom]++]
                        if (!seen[dependency]) {
                            seen[dependency] = true
                            todo.addLast(dependency)
                        }
                    } else {
                        order += todo.removeLast()
                    }
                }
            }

            val componentOf = IntArray(size) { -1 }
            val components = ArrayList<IntArray>()
            for (start in order.asReversed()) if (componentOf[start] < 0) {
                val component = components.size
                val atoms = ArrayList<Int>()
                componentOf[start] = component
                todo.addLast(start)
                while (todo.isNotEmpty()) {
                    val atom = todo.removeLast()
                    atoms += atom
                    for (dependency in reverse[atom]) if (componentOf[dependency] < 0) {
                        componentOf[dependency] = component
                        todo.addLast(dependency)
                    }
                }
                components += atoms.toIntArray()
            }
            return componentOf to components.toTypedArray()
        }

        /** Outside atoms use the supplied bound; inside this component, only already-certain atoms seed derivation. */
        private fun seed(bound: BitSet, atoms: IntArray): BitSet = (bound.clone() as BitSet).apply {
            for (atom in atoms) {
                clear(atom)
                if (atLeast[atom]) set(atom)
            }
        }

        /**
         * The ranges of aggregates, when at most the atoms of [atMost] are true, while the bounds stay the
         * same. The values of an assignment share the list of its elements, so each range is computed once
         * for them. (Other aggregates do not share one: an aggregate without elements is never kept.)
         */
        private inner class Ranges {
            private val known = IdentityHashMap<List<GAggElement>, AggRange>()

            /** Whether the aggregate literal [l] holds, if its range tells. */
            fun holds(l: GAggLit): Option<Boolean> {
                val (fn, elements, guards) = l.aggregate
                val range = known.getOrPut(elements) {
                    rangeOf(fn, elements.filter { e -> e.pos.all { atMost[it] } && e.neg.none { atLeast[it] } }, ::isCertain)
                }
                return range.satisfies(guards).map { it != l.negated }
            }
        }

        private fun isCertain(e: GAggElement): Boolean = e.pos.all { atLeast[it] } && e.neg.none { atMost[it] }

        /**
         * The range of a positive aggregate whose elements need atoms that are being derived: an element is added
         * once they are. [users] are the rules whose aggregates have these elements (see [Ranges]).
         */
        private inner class GrowingRange(fn: AggFunction) {
            val range = AggRange(fn)
            val users = IntList()
            var changed = false
        }

        /**
         * The atoms derivable from [seed] by [rules], ignoring their negative literals, if a rule is used when
         * its aggregates may hold ([possibly]), or when they hold for certain. The elements of a positive aggregate
         * are [possibly] founded on the atoms derived so far; all others are judged by the last bounds
         * (a negated aggregate is not founded on what is derived).
         *
         * The rules with aggregates are judged in rounds, when nothing follows from the others any more, but
         * only those that were not judged yet or have an aggregate whose range has changed since. Every
         * element is added to a range once, so all rounds together take no longer than the size of the rules, even if
         * each round derives a single atom.
         */
        private fun derive(rules: List<GRule>, possibly: Boolean, seed: BitSet): BitSet {
            val out = BitSet().apply { or(seed) }
            val queue = ArrayDeque<Int>()
            fun add(atom: Int) {
                if (!out[atom]) {
                    out.set(atom); queue.addLast(atom)
                }
            }
            val fixed = Ranges()
            val growing = IdentityHashMap<List<GAggElement>, GrowingRange>()
            fun holds(l: GAggLit): Boolean {
                val range = if (l.negated) null else growing[l.aggregate.elements]
                return (if (range == null) fixed.holds(l) else range.range.satisfies(l.aggregate.guards)).getOrElse { possibly }
            }

            // What waits for atoms: the rules, and after them the elements of the growing ranges.
            val elements = ArrayList<Pair<GAggElement, GrowingRange>>()
            if (possibly) rules.forEachIndexed { i, r ->
                for (l in r.body.aggs) if (!l.negated) {
                    val range = growing.getOrPut(l.aggregate.elements) {
                        GrowingRange(l.aggregate.function).also { g ->
                            for (e in l.aggregate.elements) if (e.neg.none { atLeast[it] }) elements += e to g
                        }
                    }
                    range.users.add(i)
                }
            }
            val missing = IntArray(rules.size + elements.size)
            val waiting = HashMap<Int, IntList>()
            fun wait(i: Int, atoms: List<Int>) {
                for (a in atoms) if (!out[a]) {
                    missing[i]++
                    waiting.getOrPut(a) { IntList() }.add(i)
                }
            }

            // The rules with aggregates to judge in the next round (each once), and the ranges that changed since the last.
            var toJudge = IntList()
            val judging = BitSet()
            val used = BitSet()
            val changed = ArrayList<GrowingRange>()
            fun judge(rule: Int) {
                if (missing[rule] == 0 && !used[rule] && !judging[rule]) {
                    judging.set(rule); toJudge.add(rule)
                }
            }
            fun ready(i: Int) {
                if (i < rules.size) {
                    if (rules[i].body.aggs.isEmpty()) rules[i].head.forEach(::add) else judge(i)
                } else {
                    val (e, g) = elements[i - rules.size]
                    if (g.range.add(e.tuple, isCertain(e)) && !g.changed) {
                        g.changed = true; changed += g
                    }
                }
            }
            rules.forEachIndexed { i, r -> wait(i, r.body.pos) }
            elements.forEachIndexed { j, (e, _) -> wait(rules.size + j, e.pos) }
            for (i in missing.indices) if (missing[i] == 0) ready(i)
            while (true) {
                while (queue.isNotEmpty()) {
                    val waited = waiting[queue.removeFirst()] ?: continue
                    for (j in 0 until waited.size) if (--missing[waited[j]] == 0) ready(waited[j])
                }
                for (g in changed) {
                    g.changed = false
                    for (j in 0 until g.users.size) judge(g.users[j])
                }
                changed.clear()
                if (toJudge.isEmpty()) return out
                val round = toJudge
                toJudge = IntList()
                judging.clear()
                // All are judged before any is used: the atoms derived by one must not depend on the order.
                for (j in 0 until round.size) if (rules[round[j]].body.aggs.all(::holds)) used.set(round[j])
                for (j in 0 until round.size) if (used[round[j]]) rules[round[j]].head.forEach(::add)
            }
        }

        private val ranges = Ranges()

        fun isTrue(atom: Int): Boolean = atLeast[atom]

        /** Whether [body] may hold: its positive atoms may be true, its negative ones are not certain, and no aggregate is false. */
        fun mayHold(body: GBody): Boolean = body.pos.all { atMost[it] } && body.neg.none { atLeast[it] } &&
            body.aggs.all { l -> ranges.holds(l).getOrElse { true } }
    }

    /** The distinct non-null values of [f] on [items], in order; [f] runs on several threads if there are many. */
    private fun <A, B : Any> distinctInParallel(items: Collection<A>, f: (A) -> B?): List<B> {
        val tasks = tasks
        if (tasks == null || items.size * WORK_PER_RULE < parallelism.minWork) return items.mapNotNull(f).distinct()
        val source = items as? List<A> ?: ArrayList(items)
        val out = LinkedHashSet<B>()
        val perPart = (parallelism.partWork / WORK_PER_RULE).coerceIn(1, Int.MAX_VALUE.toLong()).toInt()
        val parts = ((source.size.toLong() + perPart - 1) / perPart).toInt()
        tasks.forEachInOrder(
            parts,
            compute = { part, _ -> source.subList(part * perPart, minOf(source.size.toLong(), part.toLong() * perPart + perPart).toInt()).mapNotNull(f) },
            consume = { out += it; true },
        )
        return out.toList()
    }

    /** Removes true facts from a body; `null` if a fact occurs negatively (the body is false). */
    private fun simplified(b: GBody): GBody? {
        if (b.neg.any { certain[it] }) return null
        if (b.pos.none { certain[it] }) return b
        return b.copy(pos = b.pos.filterNot { certain[it] })
    }

    // ==========================================================================================
    // Relation storage with lazily built hash indexes
    // ==========================================================================================

    private class Relation(arity: Int) {
        val atoms = ArrayList<Atom>()

        /**
         * The arguments of the atoms by position: `columns[k][p]` is argument k of atom p. Scans read
         * these arrays instead of the atoms; they hold [Term]s, typed `Any?` as [Bindings] are.
         */
        var columns: Array<Array<Any?>> = Array(arity) { arrayOfNulls(16) }
            private set

        /**
         * The id of each atom, or -1 for an atom with named arguments or a path (only possible in
         * facts given as atoms): rebuilding such an atom from a rule does not give the same atom.
         */
        val ids = IntList()

        /**
         * Hash indexes by mask of key arguments. A key on one argument is the argument itself, a key on
         * several is the list of them (in order).
         */
        private val indexes = HashMap<Long, HashMap<Any, IntList>>()

        val size: Int get() = atoms.size

        fun add(atom: Atom, id: Int) {
            val position = atoms.size
            atoms += atom
            ids.add(if (atom.names == null && atom.path == null) id else -1)
            if (columns.isNotEmpty() && position == columns[0].size) columns = Array(columns.size) { columns[it].copyOf(2 * position) }
            for (k in columns.indices) columns[k][position] = atom.args[k]
            for ([mask, index] in indexes) index.getOrPut(key(atom, mask)) { IntList() }.add(position)
        }

        /** The index on the arguments in [mask], built on first use and kept up to date by [add]. */
        @Synchronized // Several threads ground the aggregates of a constraint (see [Split]).
        fun index(mask: Long): HashMap<Any, IntList> = indexes.getOrPut(mask) {
            val idx = HashMap<Any, IntList>()
            atoms.forEachIndexed { p, a -> idx.getOrPut(key(a, mask)) { IntList() }.add(p) }
            idx
        }

        private fun key(atom: Atom, mask: Long): Any {
            if (mask and (mask - 1) == 0L) return atom.args[java.lang.Long.numberOfTrailingZeros(mask)]
            val out = ArrayList<Term>(java.lang.Long.bitCount(mask))
            for (i in atom.args.indices) if (mask and (1L shl i) != 0L) out += atom.args[i]
            return out
        }
    }
}
