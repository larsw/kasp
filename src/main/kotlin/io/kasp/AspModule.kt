package io.kasp

import arrow.core.Either
import arrow.core.raise.Raise
import arrow.core.raise.either
import io.kasp.mapping.ClassMapping
import io.kasp.mapping.FactWriter
import io.kasp.mapping.FieldMapping
import io.kasp.mapping.Mapper
import io.kasp.mapping.ValueShape
import io.kasp.module.PredicateSchema
import io.kasp.module.SchemaRewriter
import io.kasp.syntax.Atom
import io.kasp.syntax.Program
import io.kasp.syntax.Term
import io.kasp.syntax.parse
import kotlin.reflect.KClass
import kotlin.reflect.KType
import kotlin.reflect.full.isSubclassOf
import kotlin.reflect.typeOf

/**
 * A JASP module: an ASP program together with the mappings that connect it to Kotlin values.
 *
 * | JASP                                   | kasp                                             |
 * |----------------------------------------|--------------------------------------------------|
 * | `<# in=arcs::arc out=res::col ... #>`  | `aspModule { input("arc", arcs); rules("...") }` |
 * | `<#+ (m) ... #>` (module increment)    | `m.rules("...")` / `m += "..."` — no solving     |
 * | `${javaExpr}`                          | Kotlin string templates, `term(value)`           |
 * | `for_each_answerset` / `if_no_answerset` | `solve()` returns a lazy `Sequence<AnswerSet>` |
 * | `out=res::col`                         | `answerSet[relation<Colored>("col")]`            |
 * | `p(name: X)` (named notation)          | the same, resolved against mapped schemas        |
 * | `[e.skills](E, S)` (navigation)        | the same                                         |
 * | `fromTable=...`                        | `io.kasp.jdbc.fromTable(...)`                    |
 *
 * Modules are mutable builders: rules, inputs and outputs can be added at any time, and every
 * call to [solve] maps the *current* contents of the inputs to facts (like JASP, which builds
 * the facts when the module is executed).
 */
public class AspModule(
    public val name: String = "module",
    public val mapper: Mapper = Mapper.Default,
) {
    private val fragments = ArrayList<String>()
    private val inputs = ArrayList<ModuleInput>()
    private val outputs = ArrayList<Relation<*>>()
    private val declaredSchemas = LinkedHashMap<String, List<String>>()
    private val constants = LinkedHashMap<String, Term>()

    // ------------------------------------------------------------------------------------------
    // Program text
    // ------------------------------------------------------------------------------------------

    /** Adds rules (a module increment): nothing is solved until [solve] is called. */
    public fun rules(text: String): AspModule = apply { fragments += text }

    public operator fun plusAssign(text: String) {
        fragments += text
    }

    /** `+"""..."""` inside the builder adds rules. */
    public operator fun String.unaryPlus() {
        fragments += this
    }

    /** Defines (or overrides) a `#const`. */
    public fun constant(name: String, value: Any?): AspModule = apply { constants[name] = term(value, mapper) }

    // ------------------------------------------------------------------------------------------
    // Inputs (JASP `in=V::P`)
    // ------------------------------------------------------------------------------------------

    @PublishedApi
    internal fun addInput(predicate: String, value: Any?, type: KType, alias: String?): AspModule =
        apply { inputs += ModuleInput.Objects(predicate, value, type, alias) }

    /** Maps every element of [values] to a fact of [predicate]. [alias] names it in navigation paths. */
    public inline fun <reified T> input(predicate: String, values: Iterable<T>, alias: String? = null): AspModule =
        addInput(predicate, values, typeOf<Iterable<T>>(), alias)

    /** Maps every entry of [values] to a fact `predicate(key..., value...)`. */
    public inline fun <reified K, reified V> input(predicate: String, values: Map<K, V>, alias: String? = null): AspModule =
        addInput(predicate, values, typeOf<Map<K, V>>(), alias)

    /** Maps a single object to a fact of [predicate]. */
    public inline fun <reified T : Any> input(predicate: String, value: T, alias: String? = null): AspModule =
        addInput(predicate, value, typeOf<T>(), alias)

    /** Maps [values] to the predicate of their class (JASP's `V::@`). */
    public inline fun <reified T : Any> input(values: Iterable<T>, alias: String? = null): AspModule =
        input(mapper.predicateOf(T::class), values, alias)

    /** Adds ground facts directly. */
    public fun facts(vararg atoms: Atom): AspModule = apply { inputs += ModuleInput.Source(null, { null }) { atoms.toList() } }

    /**
     * Adds a custom fact source, evaluated on every [solve]. [columns] (optional) give the
     * predicate a schema for named notation.
     */
    public fun source(predicate: String, columns: List<String>? = null, produce: Raise<KaspError>.() -> Collection<Atom>): AspModule =
        lazySource(predicate, { columns }, produce)

    /** Like [source], with a schema that is computed (e.g. read from a database) when the module is solved. */
    internal fun lazySource(
        predicate: String,
        columns: Raise<KaspError>.() -> List<String>?,
        produce: Raise<KaspError>.() -> Collection<Atom>,
    ): AspModule = apply { inputs += ModuleInput.Source(predicate, columns, produce) }

    // ------------------------------------------------------------------------------------------
    // Outputs and schemas
    // ------------------------------------------------------------------------------------------

    /**
     * Declares an output relation (JASP `out=V::P`): its schema becomes available to named
     * notation and its arity is checked against the rules.
     */
    public fun <T : Any> output(relation: Relation<T>): Relation<T> = relation.also { outputs += it }

    public inline fun <reified T : Any> output(predicate: String): Relation<T> = output(relation<T>(predicate))

    /** Declares column names for a predicate, enabling named notation for it. */
    public fun schema(predicate: String, vararg columns: String): AspModule = apply { declaredSchemas[predicate] = columns.toList() }

    // ------------------------------------------------------------------------------------------
    // Execution
    // ------------------------------------------------------------------------------------------

    /** The program after JASP-specific rewriting (named notation, navigation), for inspection. */
    public fun program(options: SolveOptions = SolveOptions()): Either<KaspError, Program> = either { buildProgram(options) }

    /**
     * Builds the facts from the current inputs and returns the answer sets, lazily: the solver
     * searches for the next answer set only when the sequence is advanced.
     */
    public fun solve(options: SolveOptions = SolveOptions()): Either<KaspError, Sequence<AnswerSet>> = either {
        val program = buildProgram(options)
        val writer = FactWriter(mapper)
        val facts = LinkedHashSet<Atom>()
        for (input in inputs) when (input) {
            is ModuleInput.Objects -> with(writer) { input(input.predicate, input.value, input.type) }
            is ModuleInput.Source -> facts += input.produce(this)
        }
        facts += writer.facts
        solvePipeline(program, facts, options, ObjectContext(mapper, writer.identity))
    }

    /** Objects of [relation] in the first answer set, or `null` if there is none. */
    public fun <T : Any> first(relation: Relation<T>, options: SolveOptions = SolveOptions()): Either<KaspError, Set<T>?> =
        either {
            val answer = solve(options.copy(models = 1)).bind().firstOrNull()
            answer?.get(relation)?.bind()
        }

    private fun Raise<KaspError>.buildProgram(options: SolveOptions): Program {
        val parsed = parse(fragments.joinToString("\n"), constants + options.constants)
        val (schemas, roots) = collectSchemas()
        return with(SchemaRewriter(schemas, roots, mapper)) { rewrite(parsed) }
    }

    private fun Raise<KaspError>.collectSchemas(): Pair<Map<String, PredicateSchema>, Map<String, String>> {
        val schemas = LinkedHashMap<String, PredicateSchema>()
        val roots = LinkedHashMap<String, String>()
        val visited = HashSet<KClass<*>>()

        fun register(predicate: String, schema: PredicateSchema) {
            val existing = schemas[predicate]
            if (existing == null) {
                schemas[predicate] = schema
            } else if (existing.arity != schema.arity) {
                raise(KaspError.ArityMismatch(predicate, existing.arity, schema.arity, "conflicting mappings"))
            }
        }

        fun registerClass(predicate: String, m: ClassMapping) {
            register(predicate, PredicateSchema(m.columns, if (m.isEntity) m.keyColumns.toSet() else emptySet(), m))
            roots.putIfAbsent(predicate, predicate)
            if (!visited.add(m.kClass)) return
            fun entity(cls: KClass<*>) {
                val target = with(mapper) { mapping(cls, emptySet()) }
                registerClass(target.predicate, target)
            }
            fun shape(s: ValueShape?) {
                when (s) {
                    is ValueShape.Entity -> entity(s.kClass)
                    is ValueShape.Embedded -> s.mapping.fields.filterIsInstance<FieldMapping.Reference>().forEach { entity(it.target) }
                    else -> Unit
                }
            }
            for (f in m.fields) when (f) {
                is FieldMapping.Reference -> entity(f.target)
                is FieldMapping.Embedded -> shape(ValueShape.Embedded(f.mapping))
                is FieldMapping.Association -> {
                    register(f.association.predicate, PredicateSchema(f.association.columns, emptySet(), null))
                    shape(f.association.element)
                    shape(f.association.key)
                }
                else -> Unit
            }
        }

        fun registerType(predicate: String, type: KType) {
            val cls = type.classifier as? KClass<*> ?: return
            when {
                cls.isSubclassOf(Map::class) -> {
                    val k = type.arguments.getOrNull(0)?.type ?: return
                    val v = type.arguments.getOrNull(1)?.type ?: return
                    register(predicate, PredicateSchema(columnsOf(k, "key") + columnsOf(v, "value"), emptySet(), null))
                }
                cls.isSubclassOf(Iterable::class) || cls.java.isArray ->
                    type.arguments.getOrNull(0)?.type?.let { registerType(predicate, it) }
                mapper.isBasic(cls) -> register(predicate, PredicateSchema(listOf("value"), emptySet(), null))
                else -> registerClass(predicate, with(mapper) { mapping(cls, emptySet()) })
            }
        }

        for (input in inputs) when (input) {
            is ModuleInput.Objects -> {
                registerType(input.predicate, input.type)
                roots[input.predicate] = input.predicate
                input.alias?.let { roots[it] = input.predicate }
            }
            is ModuleInput.Source -> if (input.predicate != null) {
                input.columns(this)?.let { register(input.predicate, PredicateSchema(it, emptySet(), null)) }
            }
        }
        for (r in outputs) registerType(r.predicate, r.type)
        for ((p, cols) in declaredSchemas) register(p, PredicateSchema(cols, emptySet(), null))
        return schemas to roots
    }

    private fun Raise<KaspError>.columnsOf(type: KType, prefix: String): List<String> {
        val cls = type.classifier as? KClass<*> ?: return listOf(prefix)
        if (mapper.isBasic(cls)) return listOf(prefix)
        return with(mapper) { shapeOf(type) }.columns(prefix)
    }

    override fun toString(): String = "AspModule($name)"
}

/** Creates a module and configures it with [block]. */
public fun aspModule(name: String = "module", mapper: Mapper = Mapper.Default, block: AspModule.() -> Unit = {}): AspModule =
    AspModule(name, mapper).apply(block)

internal sealed interface ModuleInput {
    class Objects(val predicate: String, val value: Any?, val type: KType, val alias: String?) : ModuleInput
    class Source(
        val predicate: String?,
        val columns: Raise<KaspError>.() -> List<String>?,
        val produce: Raise<KaspError>.() -> Collection<Atom>,
    ) : ModuleInput
}
