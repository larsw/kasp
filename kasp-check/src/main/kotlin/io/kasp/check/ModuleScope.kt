package io.kasp.check

/**
 * What a module scope shows of one module: the body of an `aspModule { }` lambda and the uses of the local `val`
 * that holds the module, or of a local `val` that holds `AspModule()`. Positions are places in the order in which
 * the module's events (calls of its members, escapes, returns) run, not source offsets: in `a().b(c())`, `a()`
 * runs first, then `c()`, then `b`.
 *
 * kasp collects a module's schemas when it is solved (`AspModule.collectSchemas`): first those of the inputs and
 * sources, in the order they were added, then those of the outputs, then the declared schemas (`schema(...)`,
 * one per predicate, the last call winning). The first schema of a predicate wins; another with another arity
 * is an error ("conflicting mappings"). Every positional atom of a predicate with a schema must have its arity,
 * and named notation needs the winning schema to have the column.
 */
internal class ModuleScope(
    val declarations: List<Declaration>,
    /** Where the module is passed on, stored, returned or captured in a way the plug-in does not follow. */
    val escapes: List<Int>,
    /** Where the module is solved or read (`solve`, `program`, `first`, `selection`, `session`). */
    val solves: List<Int>,
    /** Where the `aspModule { }` lambda is left by a `return` (not its last statement). */
    val returns: List<Int>,
    /** The places of the events in the `aspModule { }` lambda, if the module is made by one. */
    val lambda: IntRange? = null,
    /** The mapping of a class that a navigation path reaches through a reference or an association. */
    private val mappings: (ClassModel) -> Mapped<MappingModel.ClassMapping> = { Mapped.Unknown("no classes") },
) {
    /** Whether every use of the module is in the scope: then the scope shows all its declarations. */
    val closed: Boolean get() = escapes.isEmpty()

    /** A declaration the module gets, by a call from [start] to [end]. */
    class Declaration(
        val kind: Kind,
        val start: Int,
        val end: Int,
        /**
         * Whether the call is a statement of the scope's own block (the lambda body or the block of the `val`), so
         * that it is made whenever the code after it runs.
         */
        val topLevel: Boolean,
        /** Whether the call is in the `aspModule { }` lambda, which a `return` can leave. */
        val inLambda: Boolean,
        /**
         * For inputs and outputs, the schemas they register, in order (null if not known); for a declared schema,
         * its one schema (null if its predicate or columns are not constants).
         */
        val registrations: List<Registration>?,
        /** For a source: its predicate if it is a constant. */
        val predicate: String? = null,
        /**
         * For an input, the names it makes navigation roots of, each with the predicate it stands for: its predicate,
         * and its alias if it has one (null if either is not known). Others make no names roots this way.
         */
        val roots: List<Pair<String, String>>? = emptyList(),
        /** For an input or output, the message of the `MappingError` kasp certainly raises for it when the module is solved. */
        val failure: String? = null,
    ) {
        /** Whether this declaration may register a schema for [p] (anything, if not known). */
        fun mayRegister(p: String): Boolean = when (kind) {
            Kind.SOURCE -> predicate == null || predicate == p
            else -> registrations?.any { it.predicate == p } ?: true
        }

        /** The first schema of [p] this declaration registers, if it is known to register one. */
        fun first(p: String): Registration? = registrations?.firstOrNull { it.predicate == p }

        /**
         * Whether this declaration may make [name] a navigation root: an input whose predicate or alias it is, or an
         * input or output that registers a class mapping for the predicate [name] (`AspModule.collectSchemas`).
         */
        fun mayRoot(name: String): Boolean = when (kind) {
            Kind.INPUT -> (roots?.any { it.first == name } ?: true) || (registrations?.any { it.mapping != null && it.predicate == name } ?: true)
            Kind.OUTPUT -> registrations?.any { it.mapping != null && it.predicate == name } ?: true
            Kind.SOURCE, Kind.SCHEMA -> false
        }

        /** Whether the schemas it registers for [p] all have one arity (else kasp rejects it alone). */
        fun consistent(p: String): Boolean = registrations.orEmpty().filter { it.predicate == p }.map { it.arity }.distinct().size <= 1
    }

    enum class Kind {
        /** `input(...)`: registers in order with the other inputs and sources. */
        INPUT,

        /** `source(...)` and the like: registers in order with the inputs, columns not known. */
        SOURCE,

        /** `output(...)`: registers after all inputs and sources. */
        OUTPUT,

        /** `schema(...)`: registers last, the last call for a predicate winning. */
        SCHEMA,
    }

    /**
     * Whether [d] is in the module whenever a text added at [at] is: it is a statement of the scope and comes
     * before (and no `return` can leave the lambda before it, unless the text is in the lambda too, after that
     * `return`), or it comes after but nothing between the start of the scope and it can solve the module or let
     * it be solved elsewhere (no escape, no solve, no `return` out of the lambda before it). An exception between
     * them loses the module with the text.
     */
    fun certain(d: Declaration, at: Int): Boolean {
        if (!d.topLevel) return false
        val mayLeave = d.inLambda && returns.any { it < d.start }
        if (d.end <= at) return !mayLeave || lambda != null && at in lambda
        return !mayLeave && escapes.none { it < d.start } && solves.none { it < d.start }
    }

    /** The arity the schema of [p] certainly has when the module is solved with a text added at [at], if any. */
    fun arity(p: String, at: Int): Int? {
        val typed = declarations.filter { (it.kind == Kind.INPUT || it.kind == Kind.OUTPUT) && it.registrations != null && it.mayRegister(p) }
        val arities = typed.flatMap { d -> d.registrations!!.filter { it.predicate == p }.map { it.arity } }.distinct()
        val fromTyped = typed.filter { certain(it, at) }.firstNotNullOfOrNull { it.first(p) }?.arity
        if (fromTyped != null) return fromTyped.takeIf { arities.size == 1 }
        return declaredSchema(p, at)?.arity
    }

    /**
     * The schema `schema(p, ...)` certainly gives [p] when the module is solved with a text added at [at]: the scope
     * is closed, every `schema` call of the scope that may be for [p] is for [p] with the same columns, and one of
     * them is certain.
     */
    private fun declaredSchema(p: String, at: Int): Registration? {
        if (!closed) return null
        val schemas = declarations.filter { it.kind == Kind.SCHEMA && it.mayRegister(p) }
        val known = schemas.mapNotNull { it.first(p) }
        if (known.size != schemas.size || known.distinct().size != 1 || schemas.none { certain(it, at) }) return null
        return known.first()
    }

    /**
     * The schema of [p] that wins when the module is solved with a text added at [at], if it is certain. An input
     * wins if it is certain and nothing that comes before it may register [p] otherwise (and the module was not
     * passed anywhere before it); an output or a declared schema wins only in a closed scope where no input or
     * source registers [p].
     */
    fun winner(p: String, at: Int): Registration? = winning(p, at)?.schema

    /**
     * The schema of [p] that wins (see [winner]), with the [candidates] that may be the one kasp registers first: all
     * have the same columns, but they may come from different classes.
     */
    private class Winning(val schema: Registration, val candidates: List<Registration>)

    private fun winning(p: String, at: Int): Winning? {
        val inputs = declarations.filter { it.kind == Kind.INPUT || it.kind == Kind.SOURCE }
        val firstInput = inputs.filter { it.kind == Kind.INPUT && it.first(p) != null && certain(it, at) }.minByOrNull { it.start }
        if (firstInput != null) {
            val schema = firstInput.first(p)!!
            val before = inputs.filter { it.start < firstInput.start }
            val harmless = escapes.none { it < firstInput.start } &&
                before.all { e -> e.kind == Kind.INPUT && e.registrations != null && (e.first(p) == null || e.first(p) == schema) }
            return Winning(schema, before.mapNotNull { it.first(p) } + schema).takeIf { harmless && arity(p, at) == schema.arity }
        }
        if (!closed || inputs.any { it.mayRegister(p) }) return null
        val outputs = declarations.filter { it.kind == Kind.OUTPUT }
        if (outputs.any { it.registrations == null }) return null
        val firstOutput = outputs.filter { it.first(p) != null && certain(it, at) }.minByOrNull { it.start }
        if (firstOutput != null) {
            val schema = firstOutput.first(p)!!
            val before = outputs.filter { it.start < firstOutput.start }
            val harmless = before.all { e -> e.first(p) == null || e.first(p) == schema }
            return Winning(schema, before.mapNotNull { it.first(p) } + schema).takeIf { harmless && arity(p, at) == schema.arity }
        }
        if (outputs.any { it.mayRegister(p) }) return null
        return declaredSchema(p, at)?.let { Winning(it, listOf(it)) }
    }

    /**
     * What the navigation root [name] stands for when the module is solved with a text added at [at]
     * (`AspModule.collectSchemas`): an input makes its predicate and its alias roots, the last input winning, and
     * every class mapping registered for a predicate makes that predicate a root of itself if nothing did before.
     * The path then starts from the class mapping of the predicate's winning schema. Certain only in a closed scope
     * where every declaration that may make [name] a root is known and certain; [name] is certainly no root if no
     * declaration may make it one.
     */
    fun root(name: String, at: Int): Navigation.Root {
        if (!closed) return Navigation.Root.Unknown
        val rooting = declarations.filter { it.mayRoot(name) }
        if (rooting.isEmpty()) return Navigation.Root.Missing
        if (rooting.any { it.registrations == null || it.roots == null || !certain(it, at) }) return Navigation.Root.Unknown
        val explicit = rooting.filter { d -> d.kind == Kind.INPUT && d.roots!!.any { it.first == name } }.maxByOrNull { it.start }
        val p = explicit?.roots?.last { it.first == name }?.second ?: name
        val winning = winning(p, at) ?: return Navigation.Root.Unknown
        val classes = winning.candidates.map { it.mapping?.cls?.id }.distinct()
        return when {
            classes.size != 1 -> Navigation.Root.Unknown
            classes.single() == null -> Navigation.Root.NotMapped
            else -> Navigation.Root.Mapped(winning.schema.mapping ?: winning.candidates.first { it.mapping != null }.mapping!!)
        }
    }

    /** Whether no declaration of the module can give [p] a schema: the scope is closed and shows none. */
    fun noSchema(p: String): Boolean = closed && declarations.none { it.mayRegister(p) }

    /**
     * The declarations that kasp certainly rejects as conflicting: an input or output, a statement of the scope,
     * that registers a predicate with another arity than an input or output that is in the module whenever it is
     * (see [certain]) and comes before it in kasp's order (inputs in the order of the code, then outputs). Two
     * registrations of one predicate with two arities always fail, whichever comes first; the message names the
     * arities of the two, which is kasp's message unless a declaration the plug-in is not sure of comes first.
     */
    fun conflicts(): List<Conflict> {
        val typed = declarations.filter { (it.kind == Kind.INPUT || it.kind == Kind.OUTPUT) && it.topLevel && it.registrations != null }
        val ordered = typed.sortedWith(compareBy({ it.kind == Kind.OUTPUT }, { it.start }))
        val found = ArrayList<Conflict>()
        for ((i, d) in ordered.withIndex()) {
            val earlier = ordered.subList(0, i).filter { certain(it, d.start) }
            for (r in d.registrations!!) {
                val other = earlier.firstNotNullOfOrNull { e -> e.first(r.predicate)?.takeIf { it.arity != r.arity } } ?: continue
                found += Conflict(d, r.predicate, other.arity, r.arity)
                break
            }
        }
        return found
    }

    class Conflict(val declaration: Declaration, val predicate: String, val expected: Int, val actual: Int)

    /** What the checks of a text added at [at] may rely on. */
    fun schemasAt(at: Int): Schemas = object : Schemas {
        override fun arity(p: String): Int? = this@ModuleScope.arity(p, at)
        override fun winner(p: String): Registration? = this@ModuleScope.winner(p, at)
        override fun noSchema(p: String): Boolean = this@ModuleScope.noSchema(p)
        override fun root(name: String): Navigation.Root = this@ModuleScope.root(name, at)
        override fun mapping(cls: ClassModel): Mapped<MappingModel.ClassMapping> = mappings(cls)
    }
}

/** The schemas the checks of one module text may rely on, all certain when the module is solved. */
internal interface Schemas {
    /** The arity of [p]'s schema, if it certainly has one. */
    fun arity(p: String): Int?

    /** The schema of [p] that wins, if certain. */
    fun winner(p: String): Registration?

    /** Whether [p] certainly has no schema. */
    fun noSchema(p: String): Boolean

    /** What the navigation root [name] certainly stands for. */
    fun root(name: String): Navigation.Root = Navigation.Root.Unknown

    /** The mapping of a class that a navigation path reaches. */
    fun mapping(cls: ClassModel): Mapped<MappingModel.ClassMapping> = Mapped.Unknown("no classes")

    object None : Schemas {
        override fun arity(p: String): Int? = null
        override fun winner(p: String): Registration? = null
        override fun noSchema(p: String): Boolean = false
    }
}
