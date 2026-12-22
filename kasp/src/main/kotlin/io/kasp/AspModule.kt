package io.kasp

import arrow.core.Option
import arrow.core.raise.Raise
import arrow.core.toOption
import arrow.core.raise.context.raise
import io.kasp.mapping.ClassMapping
import io.kasp.mapping.FactWriter
import io.kasp.mapping.FieldMapping
import io.kasp.mapping.Mapper
import io.kasp.mapping.ValueShape
import io.kasp.module.PredicateSchema
import io.kasp.module.SchemaRewriter
import io.kasp.module.Selection
import io.kasp.module.JoinPlan
import io.kasp.module.ScheduledSource
import io.kasp.module.joinPlanOf
import io.kasp.module.readScheduled
import io.kasp.module.selectionOf
import io.kasp.syntax.atoms
import io.kasp.syntax.Atom
import io.kasp.syntax.Program
import io.kasp.syntax.Signature
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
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

    /**
     * Whether selective sources (database tables and queries, SPARQL queries and graphs) may
     * read only the rows that the rules can use; see [selectiveSource]. **Off by default**:
     * with `false` every source reads its whole relation. Switching it on speeds up large
     * sources, with two observable effects:
     *
     * - a relation that is not shown (`#show`) and not an `output` is read back by
     *   [AnswerSet.objects], `get` and [first] as only the rows that were read, not the whole
     *   source; declare the relations you read back with `output()`;
     * - the ground program differs, so the order of the answer sets can differ.
     */
    public var pushDown: Boolean = false

    // ------------------------------------------------------------------------------------------
    // Program text
    // ------------------------------------------------------------------------------------------

    /**
     * Adds rules (a module increment): nothing is solved until [solve] is called.
     *
     * [text] holds whole statements: each statement it begins ends in it, and strings and block comments
     * are closed. The texts of a module are joined with line breaks, so a statement split between two of
     * them still works, but `kasp-check`, the compile-time check of module texts, takes each text as whole
     * statements and checks every statement in it on its own (see `docs/compile-time-check.md`).
     */
    public fun rules(text: String): AspModule = apply { fragments += text }

    /** Adds rules, as [rules] does; [text] holds whole statements. */
    public operator fun plusAssign(text: String) {
        fragments += text
    }

    /** `+"""..."""` inside the builder adds rules, as [rules] does; the text holds whole statements. */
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

    /**
     * Like [source], with a schema that is computed when the module is solved, for example from
     * the metadata of a database query. Both functions run in the [Raise] context of the solve.
     */
    public fun source(
        predicate: String,
        columns: Raise<KaspError>.() -> List<String>?,
        produce: Raise<KaspError>.() -> Collection<Atom>,
    ): AspModule = lazySource(predicate, columns, produce)

    /**
     * Like [source], for a source that can filter what it reads. When the module is solved,
     * [produce] gets a function from the arity of the relation to the [Selection] of its facts
     * that the rules can use, and may read only those (or any superset): the answer sets are
     * the same either way. The selection is [Selection.All] unless the relation is hidden by
     * `#show`, is not read back as objects, is not derived by a rule, and every use of it in the
     * rules is positive, outside aggregates, and restricted by a constant or a comparison with
     * a constant; it is always [Selection.All] unless [pushDown] is on.
     */
    @KaspInternalApi
    public fun selectiveSource(
        predicate: String,
        columns: Raise<KaspError>.() -> List<String>?,
        produce: Raise<KaspError>.(selection: (arity: Int) -> Selection) -> Collection<Atom>,
    ): AspModule = apply { inputs += ModuleInput.Source(predicate, columns, produce = produce) }

    /**
     * Like [selectiveSource], for a source that produces only atoms of [predicate] and also
     * honours the memberships of the selection ([Selection.AnyOf.memberships], semi-joins with
     * other relations): it may read only the facts that satisfy the conditions and memberships
     * of at least one alternative (or any superset). When [pushDown] is on, such a source is read
     * after the inputs that produce the relations it joins with, so that the selection can carry
     * the values of the joined columns.
     */
    @KaspInternalApi
    public fun joiningSource(
        predicate: String,
        columns: Raise<KaspError>.() -> List<String>?,
        produce: Raise<KaspError>.(selection: (arity: Int) -> Selection) -> Collection<Atom>,
    ): AspModule = apply { inputs += ModuleInput.Source(predicate, columns, joining = true, produce = produce) }

    internal fun lazySource(
        predicate: String,
        columns: Raise<KaspError>.() -> List<String>?,
        produce: Raise<KaspError>.() -> Collection<Atom>,
    ): AspModule = apply { inputs += ModuleInput.Source(predicate, columns) { produce() } }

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
    context(_: Raise<KaspError>)
    public fun program(options: SolveOptions = SolveOptions()): Program = buildProgram(options).first

    /**
     * The facts of [predicate] with [arity] that the rules can use, as handed to a selective
     * source when the module is solved with [options]; for inspecting the push-down.
     */
    context(_: Raise<KaspError>)
    @KaspInternalApi
    public fun selection(predicate: String, arity: Int, options: SolveOptions = SolveOptions()): Selection =
        buildProgram(options).let { (program, mapped) -> selectionFor(program, mapped, predicate, arity) }

    /**
     * Builds the facts from the current inputs and returns the answer sets, lazily: the solver
     * searches for the next answer set only when the sequence is advanced.
     */
    context(raise: Raise<KaspError>)
    public fun solve(options: SolveOptions = SolveOptions()): AnswerSets {
        val (program, mapped) = buildProgram(options)
        val sources = inputs.filterIsInstance<ModuleInput.Source>()
        // FactWriter accumulates facts and the identity map of entities across all object inputs.
        val writer = FactWriter(mapper)
        val facts = if (pushDown) {
            // The object inputs are known first: sources may join with them.
            writeObjects(writer)
            LinkedHashSet(readJoined(program, mapped, sources, writer.facts)) + writer.facts
        } else {
            readInputs(writer)
        }
        return solvePipeline(program, facts, options, ObjectContext(mapper, writer.identity))
    }

    context(_: Raise<KaspError>)
    private fun writeObjects(writer: FactWriter) =
        inputs.filterIsInstance<ModuleInput.Objects>().forEach { writer.input(it.predicate, it.value, it.type) }

    /** The facts of all inputs, those of the sources first, each read whole; [writer] writes the objects. */
    context(raise: Raise<KaspError>)
    internal fun readInputs(writer: FactWriter): Set<Atom> {
        val sourced = inputs.filterIsInstance<ModuleInput.Source>().flatMap { source -> source.produce(raise) { Selection.All } }
        writeObjects(writer)
        return LinkedHashSet(sourced) + writer.facts
    }

    /**
     * Starts a session with this module: a program that can be solved again and again, under different
     * assumptions, and grow in between. See [AspSession].
     *
     * The session gets a copy of the module. Its inputs, sources included, are read once, now, and whole:
     * [pushDown] has no effect in a session, because an assumption may name a row that no rule uses. The
     * constants and grounding threads of [options] hold for the whole session, the others are the
     * defaults for its calls of [AspSession.solve].
     */
    context(_: Raise<KaspError>)
    public fun session(options: SolveOptions = SolveOptions()): AspSession = AspSession.open(this, options)

    /**
     * The constants and schemas of this module and of [increment] in one module, which has no rules and
     * keeps no data: its inputs have the types, but not the values, and sources the columns read now.
     */
    context(raise: Raise<KaspError>)
    internal fun declarationsWith(increment: AspModule): AspModule = AspModule(name, mapper).also { all ->
        all.inputs += inputs
        increment.inputs.mapTo(all.inputs) { input ->
            when (input) {
                is ModuleInput.Objects -> ModuleInput.Objects(input.predicate, null, input.type, input.alias)
                is ModuleInput.Source -> {
                    val columns = input.predicate?.let { input.columns(raise) }
                    ModuleInput.Source(input.predicate, { columns }) { emptyList() }
                }
            }
        }
        all.outputs += outputs + increment.outputs
        all.declaredSchemas += declaredSchemas + increment.declaredSchemas
        all.constants += constants + increment.constants
    }

    /** All rules added so far. */
    internal val programText: String get() = fragments.joinToString("\n")

    /** The constants defined for the module, which override those in its rules. */
    internal val definedConstants: Map<String, Term> get() = constants

    /**
     * What rewrites the module's syntax: the schemas are collected once, and each call gives a new rewriter,
     * which is for one program.
     */
    context(_: Raise<KaspError>)
    internal fun rewriters(): () -> SchemaRewriter = collectSchemas().let { (schemas, roots) -> { SchemaRewriter(schemas, roots, mapper) } }

    /**
     * The facts of [sources] with push-down: each source gets its selection, and joining sources
     * are read after the relations they join with (see [readScheduled]). The facts are returned
     * in the order of the sources, as without push-down.
     */
    context(raise: Raise<KaspError>)
    private fun readJoined(program: Program, mapped: Set<String>, sources: List<ModuleInput.Source>, known: Collection<Atom>): List<Atom> {
        val signatures = program.statements.flatMap { st -> st.atoms().map { it.first.signature } }.distinct().groupBy { it.name }
        val plans = HashMap<Signature, JoinPlan>()
        return readScheduled(
            sources.map { ScheduledSource(it, it.predicate, it.joining) },
            known,
            signatures,
            { signature -> plans.getOrPut(signature) { joinPlanOf(program, signature, mapped) } },
            joinValuesLimit,
        ) { source, selection -> source.produce(raise, selection) }.flatten()
    }

    /**
     * The most values of a joined column that a semi-join passes to a source (as an SQL `IN`
     * list or a SPARQL filter); with more, the source reads without that join. Lower it for a
     * database that limits the length of `IN` lists.
     */
    @KaspInternalApi
    public var joinValuesLimit: Int = 1000

    /**
     * Objects of [relation] in the first answer set, or [arrow.core.None] if the module has no
     * answer set. An answer set without atoms of the relation gives `Some(emptySet())`.
     */
    context(_: Raise<KaspError>)
    public fun <T : Any> first(relation: Relation<T>, options: SolveOptions = SolveOptions()): Option<Set<T>> =
        solve(options.copy(models = 1)).firstOrNull().toOption().map { it[relation] }

    private fun selectionFor(program: Program, mapped: Set<String>, predicate: String, arity: Int): Selection =
        if (pushDown) selectionOf(program, Signature(predicate, arity), mapped) else Selection.All

    /** The rewritten program, and the predicates that the object mapping reads (never pushed down). */
    context(_: Raise<KaspError>)
    private fun buildProgram(options: SolveOptions): Pair<Program, Set<String>> {
        val parsed = parseProgram(programText, constants + options.constants)
        val (schemas, roots, mapped) = collectSchemas()
        return SchemaRewriter(schemas, roots, mapper).rewrite(parsed) to mapped
    }

    context(raise: Raise<KaspError>)
    internal fun collectSchemas(): Triple<Map<String, PredicateSchema>, Map<String, String>, Set<String>> {
        val schemas = LinkedHashMap<String, PredicateSchema>()
        val roots = LinkedHashMap<String, String>()
        val visited = HashSet<KClass<*>>()
        val mapped = LinkedHashSet<String>()

        fun register(predicate: String, schema: PredicateSchema, objects: Boolean = true) {
            if (objects) mapped += predicate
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
                val target = mapper.mapping(cls)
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
                else -> registerClass(predicate, mapper.mapping(cls))
            }
        }

        for (input in inputs) when (input) {
            is ModuleInput.Objects -> {
                registerType(input.predicate, input.type)
                roots[input.predicate] = input.predicate
                input.alias?.let { roots[it] = input.predicate }
            }
            is ModuleInput.Source -> if (input.predicate != null) {
                input.columns(raise)?.let { register(input.predicate, PredicateSchema(it, emptySet(), null), objects = false) }
            }
        }
        for (r in outputs) registerType(r.predicate, r.type)
        for ((p, cols) in declaredSchemas) register(p, PredicateSchema(cols, emptySet(), null), objects = false)
        return Triple(schemas, roots, mapped)
    }

    context(raise: Raise<KaspError>)
    private fun columnsOf(type: KType, prefix: String): List<String> {
        val cls = type.classifier as? KClass<*> ?: return listOf(prefix)
        if (mapper.isBasic(cls)) return listOf(prefix)
        return mapper.shapeOf(type).columns(prefix)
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
        /** Produces only atoms of [predicate] and honours memberships (see [AspModule.joiningSource]). */
        val joining: Boolean = false,
        val produce: Raise<KaspError>.(selection: (arity: Int) -> Selection) -> Collection<Atom>,
    ) : ModuleInput
}
