package io.kasp

import arrow.core.Option
import arrow.core.raise.Raise
import arrow.core.raise.context.raise
import arrow.core.toOption
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundParallelism
import io.kasp.ground.GroundProgram
import io.kasp.ground.KeptGrounder
import io.kasp.mapping.FactWriter
import io.kasp.module.SchemaRewriter
import io.kasp.solve.KeptProgram
import io.kasp.solve.ModelSequence
import io.kasp.solve.SatTuning
import io.kasp.solve.SolverCounters
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.IncludeResolver
import io.kasp.syntax.Literal
import io.kasp.syntax.ParseUnit
import io.kasp.syntax.Program
import io.kasp.syntax.ProgramSource
import io.kasp.syntax.Rule
import io.kasp.syntax.Term
import io.kasp.syntax.evaluate

/**
 * A program that can be solved repeatedly, under different assumptions, and grow in between (multi-shot
 * solving). Made by [AspModule.session] or [Kasp.session]:
 *
 * ```
 * val session = kasp { Kasp.session("{ a; b }. c :- a, b.") }
 * kasp {
 *     session.solve("a, not c").toList()   // the answer sets that contain a, but not c
 *     session.add(":- b, not a.")          // from now on
 *     session.solve().toList()
 * }
 * ```
 *
 * [solve] gives the answer sets that the whole program, with everything added so far, has when it is
 * solved from scratch; the order, and so which one comes first, can differ. The session is faster because
 * the program is ground once for all calls between two additions, and because on one thread and without
 * weak constraints the solver keeps what it has learnt from call to call. The same calls in the same order
 * give the same results on one thread.
 *
 * Both also survive many additions. An addition is ground alone if it defines only predicates that nothing
 * in the session mentions yet, as constraints and rules for new predicates do. The solver goes on if the
 * ground rules so far stay as they are and none is added for their atoms: also after a fact such as
 * `time(7).` that gives the rules new instances for new atoms, but not after another rule or fact for an
 * atom that the solver already has. Otherwise that part starts over, which changes the time only.
 *
 * Only [add] changes the program, and nothing can be removed from it. What must be switched on and off is
 * an external atom: `#external closed(R) : road(R).` and `assign("closed(a)", true)`, which holds until it is
 * assigned again. For one call, it can also be a choice with an assumption: `{ closed(R) } :- road(R).` and
 * `solve("closed(a), not closed(b)")`.
 *
 * The solver is kept only while a call asks for one answer set. Once a second one is asked for, as `toList()`
 * and `single()` do with [SolveOptions.models] 0, the next call starts a new solver, also after an
 * addition. For a yes or no question, use [isSatisfiable].
 *
 * A session, together with the answer sets it returns, is for one thread at a time.
 */
public class AspSession private constructor(
    private var state: State,
    private val options: SolveOptions,
    private val tuning: SatTuning,
    private val grounder: KeptGrounder,
) {
    /** The time spent on grounding that no [solve] has reported yet. */
    private var groundNanos = 0L

    /** The values that [assign] gave, none for `free`. Those of atoms that are not external at the moment are void. */
    private val assigned = HashMap<Atom, Option<Boolean>>()

    /** Set while [extend] runs: an addition made by a source it reads would be overwritten. */
    private var extending = false

    /**
     * Everything the session was given, and its ground program. Never changed, except that the solver engine
     * moves on to the next [program]: [add] replaces it as a whole.
     */
    private class State(
        val source: ParseUnit,
        /** The constants and schemas so far, without rules or data. */
        val declarations: AspModule,
        val facts: Set<Atom>,
        val objects: ObjectContext,
        val program: KeptProgram,
        /** For assumptions, so that a call does not collect the schemas again. */
        val rewriter: () -> SchemaRewriter,
    )

    /** Whether the next call on one thread goes on with what the solver has learnt; for tests. */
    internal val hasEngine: Boolean get() = state.program.hasEngine

    /** How many additions were grounded alone; for tests. */
    internal val extensions: Int get() = grounder.extensions

    /** Adds rules, as [add] with a module increment does. */
    context(_: Raise<KaspError>)
    public fun add(rules: String): Unit = extend(AspModule().rules(rules))

    /**
     * Adds what [increment] declares: rules, inputs, facts, sources, outputs, schemas and constants, as if
     * the module of this session had had them from the start. A `#const` also applies to the rules that
     * are already there.
     *
     * The additions take effect at once: they are read and ground now, and if that raises an error, the
     * session stays as it was. So every statement must be complete, and several additions are cheaper in
     * one call. Inputs and sources are read once, now, and whole ([AspModule.pushDown] has no effect).
     *
     * Answer sets that an earlier [solve] returned stay valid. They are those of the program at that time.
     */
    context(_: Raise<KaspError>)
    public fun add(increment: AspModule.() -> Unit): Unit =
        extend(AspModule(state.declarations.name, state.declarations.mapper).apply(increment))

    /**
     * Gives the external atom [atom] the truth value [value], or leaves it free if that is `null`: then there are
     * answer sets with and without it, as for a choice. The value holds for all further calls, until the
     * atom is assigned again; until the first time, that of its `#external` declaration holds.
     *
     * ```
     * val session = kasp { Kasp.session("road(a;b). #external closed(R) : road(R). open(R) :- road(R), not closed(R).") }
     * kasp {
     *     session.assign("closed(a)", true)
     *     session.solve()                    // closed(a), open(b)
     * }
     * ```
     *
     * [solve] then gives the answer sets that the program has from scratch if the declarations of the atom
     * have this value. So `true` gives the atom support, as a fact does and an assumption does not.
     * Nothing is ground again, and the solver goes on with what it has learnt. Answer sets that an
     * earlier [solve] returned stay valid.
     *
     * It is an error, which changes nothing, if the atom is not external now: no declaration selects it, one
     * releases it (`[release]`), or a rule or fact defines it. If a later [add] defines the atom, the rule decides
     * and the value is void, but not forgotten: it holds again if a further addition makes the rule's body false.
     * Another declaration of the atom does not change the assigned value.
     *
     * The atom is written as in an assumption: ground after constants are replaced and arithmetic is
     * evaluated, and with all columns in named notation. `-a` is an atom of its own.
     *
     * The value is that of the atom as written now: if a later `#const` changes what [atom] stood for, the atom
     * it stands for then has its declared value. An assignment made inside an [add] block takes effect there
     * and stays, also if that `add` fails.
     */
    context(_: Raise<KaspError>)
    public fun assign(atom: String, value: Boolean?): Unit =
        assign(state.source.body(atom, constantsWith(state.declarations)), atom, value)

    /** Like [assign] with text, for an atom whose arguments are already terms: constants are not replaced in them. */
    context(_: Raise<KaspError>)
    public fun assign(atom: Atom, value: Boolean?): Unit = assign(listOf(AtomLiteral(atom)), atom.toString(), value)

    context(_: Raise<KaspError>)
    private fun assign(literals: List<Literal>, text: String, value: Boolean?) {
        val target = "an external atom"
        val atom = groundLiterals(literals, target).singleOrNull()?.takeIf { !it.negated }?.atom
            ?: raise(KaspError.ConversionError(text, target, "exactly one atom can be assigned, without 'not'"))
        if (atom !in state.program.gp.externals) {
            raise(KaspError.ConversionError(atom.toString(), target, "no #external declaration selects it, or it is released, or a rule defines it"))
        }
        assigned[atom] = value.toOption()
    }

    /**
     * The answer sets in which the literals [assuming] hold, a comma-separated list such as
     * `"col(oslo,red), not col(bergen,blue)"`; all answer sets if it is empty. The assumptions hold for
     * this call only.
     *
     * Assuming `a, not b` is the same as adding the constraints `:- not a.` and `:- b.` An assumption gives
     * its atom no support: if no rule derives `a`, there is no answer set. With weak constraints, the
     * optimal answer sets are the best of those in which the assumptions hold.
     *
     * Every literal must be a ground atom or its negation, after constants are replaced and arithmetic is
     * evaluated. Named notation needs all columns.
     *
     * The search happens while the result is read, see [AnswerSets]. [options] are those given when the
     * session was made, unless others are given here. The constants and grounding threads were fixed then:
     * here they must be left unset or be the same. If a [SolveOptions.monitor] is given, it observes this
     * call, with the time spent on grounding since the previous call.
     *
     * @throws IllegalArgumentException if [options] have constants or [SolveOptions.groundingThreads] other
     * than those of the session.
     */
    context(_: Raise<KaspError>)
    public fun solve(assuming: String = "", options: SolveOptions = this.options): AnswerSets =
        search(state.source.body(assuming, constantsWith(state.declarations)), options)

    /** Like [solve] with text, for literals that are already terms: constants are not replaced in them. */
    context(_: Raise<KaspError>)
    public fun solve(assuming: Collection<AtomLiteral>, options: SolveOptions = this.options): AnswerSets =
        search(assuming.toList(), options)

    /**
     * Whether there is an answer set in which the literals [assuming] hold; see [solve]. Asks for one answer
     * set and ignores weak constraints, so it keeps the solver for the next call.
     */
    context(_: Raise<KaspError>)
    public fun isSatisfiable(assuming: String = "", options: SolveOptions = this.options): Boolean =
        solve(assuming, options.toDecide()).any()

    /** Like [isSatisfiable] with text, for literals that are already terms. */
    context(_: Raise<KaspError>)
    public fun isSatisfiable(assuming: Collection<AtomLiteral>, options: SolveOptions = this.options): Boolean =
        solve(assuming, options.toDecide()).any()

    private fun SolveOptions.toDecide(): SolveOptions = copy(models = 1, optimization = Optimization.IGNORE)

    /**
     * Objects of [relation] in the first answer set in which the literals [assuming] hold, or
     * [arrow.core.None] if there is no such answer set; see [solve] and [AspModule.first].
     */
    context(_: Raise<KaspError>)
    public fun <T : Any> first(relation: Relation<T>, assuming: String = "", options: SolveOptions = this.options): Option<Set<T>> =
        solve(assuming, options.copy(models = 1)).firstOrNull().toOption().map { it[relation] }

    context(_: Raise<KaspError>)
    private fun search(assuming: List<Literal>, options: SolveOptions): AnswerSets {
        require(options.constants.isEmpty() || options.constants == this.options.constants) {
            "the constants of a session are fixed when it is made: ${this.options.constants}, not ${options.constants}"
        }
        require(options.groundingThreads == 0 || options.groundingThreads == this.options.groundingThreadCount) {
            "the grounding threads of a session are fixed when it is made: " +
                "${this.options.groundingThreadCount}, not ${options.groundingThreads}"
        }
        val state = state
        val atoms = groundLiterals(assuming, "an assumption")
        val counters = SolverCounters()
        options.monitor?.attach(counters)
        counters.grounded(state.program.gp, groundNanos)
        groundNanos = 0
        val ids = state.program.gp.ids
        // The value of an external atom is an assumption too: the ground program has a choice for each.
        val values = state.program.gp.externals.mapNotNull { (atom, declared) ->
            assigned.getOrDefault(atom, declared).map { AtomLiteral(atom, negated = !it) }.getOrNull()
        }
        val assumed = (values + atoms).mapNotNull { (atom, negated) -> ids[atom]?.let { if (negated) it * 2 + 1 else it * 2 } }
        // An atom that the ground program does not have is false in every answer set.
        val models = if (atoms.any { !it.negated && it.atom !in ids }) {
            ModelSequence.of(emptySequence())
        } else {
            state.program.answerSets(
                assumed.distinct().toIntArray(), options.models, options.optimization, options.optimizationStrategy, counters, options.threads,
            )
        }
        return toAnswerSets(state.program.gp, models, state.objects)
    }

    /** The [literals] with positional arguments and without arithmetic; an error unless all are ground (negated) atoms. [target] says what for. */
    context(_: Raise<KaspError>)
    private fun groundLiterals(literals: List<Literal>, target: String): List<AtomLiteral> {
        fun fail(literal: Literal, detail: String): Nothing = raise(KaspError.ConversionError(literal.toString(), target, detail))
        if (literals.isEmpty()) return emptyList()
        for (l in literals) {
            if (l !is AtomLiteral) fail(l, "it must be an atom or a negated atom")
            if (l.atom.isNavigation) fail(l, "define an atom for the navigation in a rule, and use that")
        }
        val rewritten = state.rewriter().rewrite(Program(listOf(Rule(null, literals)))).statements.single() as Rule
        return rewritten.body.zip(literals) { literal, given ->
            val (atom, negated) = literal as AtomLiteral
            val args = atom.args.map { it.evaluate(emptyMap()) ?: fail(given, "every argument must have a value") }
            AtomLiteral(Atom(atom.predicate, args), negated)
        }
    }

    /** Reads and grounds [increment]. Nothing changes before all of that has succeeded. */
    context(_: Raise<KaspError>)
    private fun extend(increment: AspModule) {
        check(!extending) { "add was called while another add of this session was reading its inputs" }
        extending = true
        try {
            replaceState(increment)
        } finally {
            extending = false
        }
    }

    context(_: Raise<KaspError>)
    private fun replaceState(increment: AspModule) {
        val source = state.source.copy().also { it.read(ProgramSource(increment.programText)) }
        val declarations = state.declarations.declarationsWith(increment)
        val rewriter = declarations.rewriters()
        val program = rewriter().rewrite(source.program(constantsWith(declarations)))
        val writer = FactWriter(declarations.mapper, HashMap(state.objects.identity))
        val facts = state.facts + increment.readInputs(writer)
        val start = System.nanoTime()
        val gp = grounder.ground(CoreRewriter.rewrite(program, assignable = true), facts)
        val grown = state.program.grownTo(gp)
        groundNanos += System.nanoTime() - start
        state = State(source, declarations, facts, ObjectContext(declarations.mapper, writer.identity), grown, rewriter)
    }

    private fun constantsWith(declarations: AspModule): Map<String, Term> = declarations.definedConstants + options.constants

    override fun toString(): String = "AspSession(${state.declarations.name})"

    internal companion object {
        private val EMPTY = GroundProgram(emptyList(), BooleanArray(0), BooleanArray(0), emptyList(), emptyList(), inconsistent = false)

        /** A session with [module]; the tests choose [tuning] and [parallelism]. */
        context(_: Raise<KaspError>)
        fun open(
            module: AspModule,
            options: SolveOptions,
            tuning: SatTuning = SatTuning.DEFAULT,
            parallelism: GroundParallelism = GroundParallelism(options.groundingThreadCount),
        ): AspSession {
            val nothing = State(
                ParseUnit(IncludeResolver.NONE), AspModule(module.name, module.mapper), emptySet(),
                ObjectContext(module.mapper, emptyMap()), KeptProgram(EMPTY, tuning),
                // Replaced by `extend` below before any assumption can be read.
                { SchemaRewriter(emptyMap(), emptyMap(), module.mapper) },
            )
            return AspSession(nothing, options, tuning, KeptGrounder(parallelism)).also { it.extend(module) }
        }
    }
}
