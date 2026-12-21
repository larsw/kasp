package io.kasp

import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.either
import arrow.core.raise.ensureNotNull
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundParallelism
import io.kasp.ground.GroundProgram
import io.kasp.ground.Grounder.Companion.ground
import io.kasp.mapping.EntityKey
import io.kasp.mapping.Mapper
import io.kasp.mapping.ObjectReader
import io.kasp.solve.ModelSequence
import io.kasp.solve.SatTuning
import io.kasp.solve.SolverCounters
import io.kasp.solve.answerSets
import io.kasp.syntax.Atom
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.Disjunction
import io.kasp.syntax.IncludeResolver
import io.kasp.syntax.Term
import io.kasp.syntax.isGround
import io.kasp.syntax.parseProgram
import kotlin.reflect.KType
import kotlin.reflect.typeOf

/** How weak constraints are taken into account when enumerating. */
public enum class Optimization {
    /** Only optimal answer sets are produced (computing the optimum first). */
    OPTIMAL,

    /**
     * Every answer set that improves on the previous one is produced; the last is optimal. Always
     * by branch and bound, whatever [SolveOptions.optimizationStrategy] says.
     */
    IMPROVING,

    /** Weak constraints are ignored for search; all answer sets are produced (with their cost). */
    IGNORE,
}

/** How optimal answer sets are searched for ([Optimization.OPTIMAL]). */
public enum class OptimizationStrategy {
    /**
     * Lexicographic branch and bound: every answer set found must be cheaper than the previous
     * one, until none is left. The only strategy that finds improving answer sets, so
     * [Optimization.IMPROVING] always uses it.
     */
    BRANCH_AND_BOUND,

    /**
     * Core-guided optimisation (OLL with stratification by weight), level by level from the
     * highest priority: the cost literals are assumed false, and each set of them that cannot all
     * be false (a core) raises the lower bound and is relaxed by a cardinality constraint, until an
     * answer set meets the lower bound. The default: usually much faster than branch and bound,
     * since it proves the optimum without improving step by step.
     */
    CORE_GUIDED,
}

/** Options for answer set enumeration. */
public data class SolveOptions(
    /** Maximum number of answer sets to produce; 0 means all. */
    val models: Int = 0,
    val optimization: Optimization = Optimization.OPTIMAL,
    /** Values for `#const` declarations (override those in the program text). */
    val constants: Map<String, Term> = emptyMap(),
    /** Receives the run's statistics; see [SolveMonitor]. */
    val monitor: SolveMonitor? = null,
    /** How [Optimization.OPTIMAL] finds the optimum; [Optimization.IMPROVING] always uses branch and bound. */
    val optimizationStrategy: OptimizationStrategy = OptimizationStrategy.CORE_GUIDED,
    /**
     * Solver threads. With 1 (the default) everything runs on the calling thread, and a program
     * always gives the same answer sets in the same order. With more:
     *  - one answer set (`models = 1`), or the optimum: a portfolio of engines with different
     *    seeds, restart policies and phases searches the same ground program, and the first to
     *    finish wins; when optimizing, core-guided engines race branch-and-bound engines and all
     *    share the best cost found. Which answer set comes first can differ from run to run.
     *  - several answer sets: the search space is split into disjoint parts, one thread
     *    enumerates each. The same answer sets come out as with one thread, each once, in an
     *    order that can differ from run to run.
     *
     * Every engine has its own copy of the SAT problem and its own learnt clauses, so memory
     * grows with the number of threads, and the speed-up is at most the number of threads
     * (a portfolio can be luckier than that, or gain nothing). [Optimization.IMPROVING] always
     * searches on the calling thread. See [AnswerSets] for when the threads end.
     *
     * Grounding uses as many threads, unless [groundingThreads] says otherwise.
     */
    val threads: Int = 1,
    /**
     * Grounding threads; 0 (the default) means as many as [threads]. With more than one, rules
     * with large joins that yield few instances are grounded in parallel. The ground program is
     * the same for every number of grounding threads, byte for byte, so with `threads = 1` the
     * answer sets come in the same order as with one grounding thread. Grounding happens during
     * the call to `solve`, and its threads have ended when `solve` returns or raises an error.
     */
    val groundingThreads: Int = 0,
) {
    init {
        require(threads >= 1) { "threads must be at least 1, but is $threads" }
        require(groundingThreads >= 0) { "groundingThreads must not be negative, but is $groundingThreads" }
    }

    /** The 0.3.0 constructor, for code compiled against it. */
    @Deprecated("Kept for binary compatibility", level = DeprecationLevel.HIDDEN)
    public constructor(
        models: Int = 0,
        optimization: Optimization = Optimization.OPTIMAL,
        constants: Map<String, Term> = emptyMap(),
        monitor: SolveMonitor? = null,
        optimizationStrategy: OptimizationStrategy = OptimizationStrategy.CORE_GUIDED,
        threads: Int = 1,
    ) : this(models, optimization, constants, monitor, optimizationStrategy, threads, 0)

    /** The 0.3.0 `copy`, for code compiled against it; keeps [groundingThreads]. */
    @Deprecated("Kept for binary compatibility", level = DeprecationLevel.HIDDEN)
    public fun copy(
        models: Int = this.models,
        optimization: Optimization = this.optimization,
        constants: Map<String, Term> = this.constants,
        monitor: SolveMonitor? = this.monitor,
        optimizationStrategy: OptimizationStrategy = this.optimizationStrategy,
        threads: Int = this.threads,
    ): SolveOptions = SolveOptions(models, optimization, constants, monitor, optimizationStrategy, threads, groundingThreads)

    /** The threads that grounding uses. */
    internal val groundingThreadCount: Int get() = if (groundingThreads == 0) threads else groundingThreads
}

/**
 * The answer sets of a program, enumerated lazily; every iteration solves anew.
 *
 * With one solver thread ([SolveOptions.threads]) the search runs on the thread that iterates,
 * only while it asks for the next answer set, and [close] does nothing.
 *
 * With more threads, an iteration starts daemon threads when its first answer set is asked for.
 * They search ahead of the consumer by a bounded number of answer sets, and end when the iteration
 * is over: after the last answer set, or after [SolveOptions.models] of them. An iteration that is
 * abandoned earlier (`take(1)`, `first { ... }`, an exception in the consumer) leaves its threads
 * waiting until [close] is called, which stops the threads of all iterations and makes them end
 * early; so close the sequence, for example with `use`, unless it is always read to its end:
 *
 * ```
 * Kasp.solve(text, SolveOptions(threads = 4)).use { answers -> answers.take(3).toList() }
 * ```
 *
 * As a safety net the threads of an iteration also stop once its iterator is garbage collected,
 * and being daemon threads they never keep the JVM alive.
 */
public class AnswerSets internal constructor(
    private val source: Sequence<AnswerSet>,
    private val onClose: () -> Unit,
) : Sequence<AnswerSet>, AutoCloseable {
    override fun iterator(): Iterator<AnswerSet> = source.iterator()

    /** Stops the solver threads of every iteration of this sequence; iterations in progress end early. */
    override fun close(): Unit = onClose()
}

/** Cost of an answer set at one priority level of the weak constraints. */
public data class Cost(val level: Long, val value: Long)

/** A typed view of a predicate: its facts are read as objects of type [T]. */
public class Relation<T : Any> @PublishedApi internal constructor(
    public val predicate: String,
    public val type: KType,
) {
    override fun toString(): String = "Relation($predicate: $type)"
}

/** A relation reading the facts of [predicate] as [T]s. */
public inline fun <reified T : Any> relation(predicate: String): Relation<T> = Relation(predicate, typeOf<T>())

/** A relation for [T] using the predicate [T] maps to by default (JASP's `::@`). */
public inline fun <reified T : Any> relation(mapper: Mapper = Mapper.Default): Relation<T> =
    Relation(mapper.predicateOf(T::class), typeOf<T>())

internal class ObjectContext(val mapper: Mapper, val identity: Map<EntityKey, Any>) {
    companion object {
        val EMPTY = ObjectContext(Mapper.Default, emptyMap())
    }
}

/**
 * An answer set. [atoms] are the atoms selected by `#show` (all atoms by default). Facts can
 * be read back as Kotlin objects with [get] / [objects], using the object mapping.
 */
public class AnswerSet internal constructor(
    private val trueAtoms: List<Atom>,
    /** The shown atoms of this answer set. */
    public val atoms: Set<Atom>,
    /** Cost per weak-constraint level, highest priority first (empty without weak constraints). */
    public val cost: List<Cost>,
    private val context: ObjectContext,
) {
    private val byPredicate by lazy { atoms.groupBy { it.predicate } }
    private val reader by lazy { ObjectReader(context.mapper, trueAtoms, context.identity) }

    /** Shown atoms with the given predicate. */
    public fun atoms(predicate: String): List<Atom> = byPredicate[predicate].orEmpty()

    public operator fun contains(atom: Atom): Boolean = atom in atoms

    /**
     * Membership test with an atom in ASP syntax, e.g. `"col(a,red)" in answerSet`.
     *
     * @throws KaspException if [atom] is not a ground atom in ASP syntax.
     */
    public operator fun contains(atom: String): Boolean = parseGroundAtom(atom) in atoms

    /** The facts of the relation's predicate as objects (JASP's output mapping `out=V::P`). */
    context(_: Raise<KaspError>)
    public operator fun <T : Any> get(relation: Relation<T>): Set<T> = list(relation).toSet()

    /** Like [get], keeping one object per fact. */
    context(_: Raise<KaspError>)
    @Suppress("UNCHECKED_CAST")
    public fun <T : Any> list(relation: Relation<T>): List<T> =
        synchronized(reader) { reader.read(relation.predicate, relation.type) } as List<T>

    /** The facts of [predicate] as objects of type [T]. */
    context(_: Raise<KaspError>)
    public inline fun <reified T : Any> objects(predicate: String): Set<T> = get(relation<T>(predicate))

    override fun toString(): String = atoms.map { it.toString() }.sorted().joinToString(" ")
}

/** JASP's `for_each_answerset { ... } if_no_answerset { ... }`. */
public inline fun Sequence<AnswerSet>.forEachAnswerSet(ifNone: () -> Unit = {}, action: (AnswerSet) -> Unit) {
    val any = fold(false) { _, answer -> action(answer); true }
    if (!any) ifNone()
}

/**
 * Runs [block], which may use every kasp operation directly, and returns its result; a
 * [KaspError] is thrown as a [KaspException]. For an `Either` instead, use Arrow's `either { }`:
 *
 * ```
 * val people: Set<Person> = kasp { Kasp.solve(text).first()[persons] }
 * val result: Either<KaspError, Set<Person>> = either { Kasp.solve(text).first()[persons] }
 * ```
 */
public inline fun <A> kasp(block: Raise<KaspError>.() -> A): A = either(block).getOrElse { throw KaspException(it) }

/**
 * Renders a Kotlin value as an ASP term, for splicing host values into rules: `"a(${term(x)})."`.
 *
 * @throws KaspException if [value] is not of a basic type of [mapper].
 */
public fun term(value: Any?, mapper: Mapper = Mapper.Default): Term = kasp { mapper.encode(value) }

/** Entry points for plain ASP programs (no object mapping). */
public object Kasp {
    /** Parses [text]; `#include` directives are read with [includes] (by default they are an error). */
    context(_: Raise<KaspError>)
    public fun parse(
        text: String,
        constants: Map<String, Term> = emptyMap(),
        includes: IncludeResolver = IncludeResolver.NONE,
    ): Program = parseProgram(text, constants, includes)

    /** The signature of 0.3.0, kept for binary compatibility; use the overload with `includes`. */
    @Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
    context(_: Raise<KaspError>)
    public fun parse(text: String, constants: Map<String, Term> = emptyMap()): Program =
        parseProgram(text, constants, IncludeResolver.NONE)

    /** Answer sets of an ASP program given as text, enumerated lazily. */
    context(_: Raise<KaspError>)
    public fun solve(text: String, options: SolveOptions = SolveOptions()): AnswerSets =
        solvePipeline(parseProgram(text, options.constants), emptyList(), options, ObjectContext.EMPTY)

    /** Answer sets of a parsed program together with additional ground facts. */
    context(_: Raise<KaspError>)
    public fun solve(
        program: Program,
        facts: Collection<Atom> = emptyList(),
        options: SolveOptions = SolveOptions(),
    ): AnswerSets = solvePipeline(program, facts, options, ObjectContext.EMPTY)

    /** A session with an ASP program given as text, which can be solved repeatedly and grow in between; see [AspSession]. */
    context(_: Raise<KaspError>)
    public fun session(text: String, options: SolveOptions = SolveOptions()): AspSession =
        AspModule().rules(text).session(options)

    /** The ground program (after simplification), rendered in ASP syntax; useful for debugging. */
    context(_: Raise<KaspError>)
    public fun ground(text: String, constants: Map<String, Term> = emptyMap()): String = ground(parseProgram(text, constants))

    /** The ground program of a parsed program (after simplification), rendered in ASP syntax. */
    context(_: Raise<KaspError>)
    public fun ground(program: Program): String = groundText(program, GroundParallelism())
}

/** The ground program as text; the same for every [parallelism]. */
context(_: Raise<KaspError>)
internal fun groundText(program: Program, parallelism: GroundParallelism): String =
    ground(CoreRewriter.rewrite(program), emptyList(), parallelism).toString()

context(_: Raise<KaspError>)
internal fun solvePipeline(
    program: Program,
    facts: Collection<Atom>,
    options: SolveOptions,
    context: ObjectContext,
    tuning: SatTuning = SatTuning.DEFAULT,
    parallelism: GroundParallelism = GroundParallelism(options.groundingThreadCount),
): AnswerSets {
    val counters = SolverCounters()
    options.monitor?.attach(counters)
    val groundStart = System.nanoTime()
    val gp = ground(CoreRewriter.rewrite(program), facts, parallelism)
    counters.grounded(gp, System.nanoTime() - groundStart)
    val models = answerSets(gp, options.models, options.optimization, options.optimizationStrategy, tuning, counters, options.threads)
    return toAnswerSets(gp, models, context)
}

/** The answer sets for the [models] of [gp]. */
internal fun toAnswerSets(gp: GroundProgram, models: ModelSequence, context: ObjectContext): AnswerSets =
    AnswerSets(models.map { m -> toAnswerSet(gp, m.trueAtoms, m.cost, context) }, models::close)

private fun toAnswerSet(gp: GroundProgram, ids: IntArray, cost: List<Pair<Long, Long>>, context: ObjectContext): AnswerSet {
    val all = ids.map { gp.atoms[it] }.filterNot { it.predicate.startsWith("__") }
    val shown = ids.filter { gp.shown[it] }.mapTo(LinkedHashSet()) { gp.atoms[it] }
    return AnswerSet(all, shown, cost.map { Cost(it.first, it.second) }, context)
}

private fun parseGroundAtom(text: String): Atom = kasp {
    val atom = ((parseProgram("$text.").statements.singleOrNull() as? Rule)
        ?.takeIf { it.body.isEmpty() }?.head as? Disjunction)
        ?.atoms?.singleOrNull()
        ?.takeIf { a -> a.args.all { it.isGround } }
    ensureNotNull(atom) { KaspError.ConversionError(text, "ground atom", "not a single ground atom") }
}
