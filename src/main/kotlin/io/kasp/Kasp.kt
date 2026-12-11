package io.kasp

import arrow.core.Either
import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.either
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundProgram
import io.kasp.ground.Grounder.Companion.ground
import io.kasp.mapping.EntityKey
import io.kasp.mapping.Mapper
import io.kasp.mapping.ObjectReader
import io.kasp.solve.answerSets
import io.kasp.syntax.Atom
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Term
import io.kasp.syntax.parse
import io.kasp.syntax.isGround
import kotlin.reflect.KType
import kotlin.reflect.typeOf

/** How weak constraints are taken into account when enumerating. */
public enum class Optimization {
    /** Only optimal answer sets are produced (computing the optimum first). */
    OPTIMAL,

    /** Every answer set that improves on the previous one is produced; the last is optimal. */
    IMPROVING,

    /** Weak constraints are ignored for search; all answer sets are produced (with their cost). */
    IGNORE,
}

/** Options for answer set enumeration. */
public data class SolveOptions(
    /** Maximum number of answer sets to produce; 0 means all. */
    val models: Int = 0,
    val optimization: Optimization = Optimization.OPTIMAL,
    /** Values for `#const` declarations (override those in the program text). */
    val constants: Map<String, Term> = emptyMap(),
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

    /** Membership test with an atom in ASP syntax, e.g. `"col(a,red)" in answerSet`. */
    public operator fun contains(atom: String): Boolean = parseGroundAtom(atom) in atoms

    /** The facts of the relation's predicate as objects (JASP's output mapping `out=V::P`). */
    public operator fun <T : Any> get(relation: Relation<T>): Either<KaspError, Set<T>> =
        list(relation).map { it.toSet() }

    /** Like [get], keeping one object per fact. */
    @Suppress("UNCHECKED_CAST")
    public fun <T : Any> list(relation: Relation<T>): Either<KaspError, List<T>> = either {
        synchronized(reader) { with(reader) { read(relation.predicate, relation.type) } } as List<T>
    }

    /** The facts of [predicate] as objects of type [T]. */
    public inline fun <reified T : Any> objects(predicate: String): Either<KaspError, Set<T>> = get(relation<T>(predicate))

    override fun toString(): String = atoms.map { it.toString() }.sorted().joinToString(" ")
}

/** JASP's `for_each_answerset { ... } if_no_answerset { ... }`. */
public inline fun Sequence<AnswerSet>.forEachAnswerSet(ifNone: () -> Unit = {}, action: (AnswerSet) -> Unit) {
    var any = false
    for (answer in this) {
        any = true
        action(answer)
    }
    if (!any) ifNone()
}

/** Renders a Kotlin value as an ASP term, for splicing host values into rules: `"a(${term(x)})."`. */
public fun term(value: Any?, mapper: Mapper = Mapper.Default): Term =
    mapper.encode(value).getOrElse { throw KaspException(it) }

/** Entry points for plain ASP programs (no object mapping). */
public object Kasp {
    public fun parse(text: String, constants: Map<String, Term> = emptyMap()): Either<KaspError, Program> =
        either { parse(text, constants) }

    /** Answer sets of an ASP program given as text. */
    public fun solve(text: String, options: SolveOptions = SolveOptions()): Either<KaspError, Sequence<AnswerSet>> =
        either { solvePipeline(parse(text, options.constants), emptyList(), options, ObjectContext.EMPTY) }

    /** Answer sets of a parsed program together with additional ground facts. */
    public fun solve(
        program: Program,
        facts: Collection<Atom> = emptyList(),
        options: SolveOptions = SolveOptions(),
    ): Either<KaspError, Sequence<AnswerSet>> =
        either { solvePipeline(program, facts, options, ObjectContext.EMPTY) }

    /** The ground program (after simplification), rendered in ASP syntax; useful for debugging. */
    public fun ground(text: String, constants: Map<String, Term> = emptyMap()): Either<KaspError, String> =
        either { ground(CoreRewriter.rewrite(parse(text, constants)), emptyList()).toString() }
}

internal fun Raise<KaspError>.solvePipeline(
    program: Program,
    facts: Collection<Atom>,
    options: SolveOptions,
    context: ObjectContext,
): Sequence<AnswerSet> {
    val gp = ground(CoreRewriter.rewrite(program), facts)
    return answerSets(gp, options.models, options.optimization).map { m -> toAnswerSet(gp, m.trueAtoms, m.cost, context) }
}

private fun toAnswerSet(gp: GroundProgram, ids: IntArray, cost: List<Pair<Long, Long>>, context: ObjectContext): AnswerSet {
    val all = ids.map { gp.atoms[it] }.filterNot { it.predicate.startsWith("__") }
    val shown = ids.filter { gp.shown[it] }.mapTo(LinkedHashSet()) { gp.atoms[it] }
    return AnswerSet(all, shown, cost.map { Cost(it.first, it.second) }, context)
}

private fun parseGroundAtom(text: String): Atom {
    val program = either { parse("$text.") }.getOrElse { throw KaspException(it) }
    val rule = program.statements.singleOrNull() as? Rule
    val head = rule?.head as? Disjunction
    val atom = head?.atoms?.singleOrNull()
    require(atom != null && rule.body.isEmpty() && atom.args.all { it.isGround }) { "not a ground atom: $text" }
    return atom
}
