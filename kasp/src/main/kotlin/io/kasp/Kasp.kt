package io.kasp

import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.either
import arrow.core.raise.ensureNotNull
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundProgram
import io.kasp.ground.Grounder.Companion.ground
import io.kasp.mapping.EntityKey
import io.kasp.mapping.Mapper
import io.kasp.mapping.ObjectReader
import io.kasp.solve.SatTuning
import io.kasp.solve.SolverCounters
import io.kasp.solve.answerSets
import io.kasp.syntax.Atom
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.Disjunction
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
)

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
    context(_: Raise<KaspError>)
    public fun parse(text: String, constants: Map<String, Term> = emptyMap()): Program = parseProgram(text, constants)

    /** Answer sets of an ASP program given as text, enumerated lazily. */
    context(_: Raise<KaspError>)
    public fun solve(text: String, options: SolveOptions = SolveOptions()): Sequence<AnswerSet> =
        solvePipeline(parseProgram(text, options.constants), emptyList(), options, ObjectContext.EMPTY)

    /** Answer sets of a parsed program together with additional ground facts. */
    context(_: Raise<KaspError>)
    public fun solve(
        program: Program,
        facts: Collection<Atom> = emptyList(),
        options: SolveOptions = SolveOptions(),
    ): Sequence<AnswerSet> = solvePipeline(program, facts, options, ObjectContext.EMPTY)

    /** The ground program (after simplification), rendered in ASP syntax; useful for debugging. */
    context(_: Raise<KaspError>)
    public fun ground(text: String, constants: Map<String, Term> = emptyMap()): String =
        ground(CoreRewriter.rewrite(parseProgram(text, constants)), emptyList()).toString()
}

context(_: Raise<KaspError>)
internal fun solvePipeline(
    program: Program,
    facts: Collection<Atom>,
    options: SolveOptions,
    context: ObjectContext,
    tuning: SatTuning = SatTuning.DEFAULT,
): Sequence<AnswerSet> {
    val counters = SolverCounters()
    options.monitor?.attach(counters)
    val groundStart = System.nanoTime()
    val gp = ground(CoreRewriter.rewrite(program), facts)
    counters.groundNanos = System.nanoTime() - groundStart
    counters.groundAtoms = gp.size.toLong()
    counters.groundRules = gp.rules.size.toLong()
    return answerSets(gp, options.models, options.optimization, options.optimizationStrategy, tuning, counters).map { m -> toAnswerSet(gp, m.trueAtoms, m.cost, context) }
}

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
