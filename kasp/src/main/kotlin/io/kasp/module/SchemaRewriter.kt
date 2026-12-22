package io.kasp.module

import arrow.core.raise.Raise
import arrow.core.raise.context.ensure
import arrow.core.raise.context.raise
import arrow.core.raise.forEachAccumulating
import io.kasp.KaspError
import io.kasp.plus
import io.kasp.ground.AUX_PREFIX
import io.kasp.mapping.ClassMapping
import io.kasp.mapping.CollectionKind
import io.kasp.mapping.FieldMapping
import io.kasp.mapping.GENERATED_VALUE
import io.kasp.mapping.Mapper
import io.kasp.mapping.ValueShape
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.ChoiceElement
import io.kasp.syntax.Disjunction
import io.kasp.syntax.Literal
import io.kasp.syntax.Program
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.atoms
import io.kasp.syntax.mapAtoms

/** Column layout of a predicate, known from an object mapping or declared explicitly. */
internal class PredicateSchema(
    val columns: List<String>,
    /** Key columns that may be left out in rule heads (they are generated when reading objects). */
    val generatedColumns: Set<Int>,
    val mapping: ClassMapping?,
) {
    val arity: Int get() = columns.size
}

/**
 * Rewrites the JASP-specific syntax into plain ASP, using the schemas of mapped predicates:
 *  - named notation `p(name: X, height: H)` becomes positional, with anonymous variables for
 *    the missing columns (in heads, missing key columns become `generatedvalue`);
 *  - navigation atoms `[root.a.b](K, V)` become auxiliary predicates defined by the joins
 *    along the path;
 *  - every mapped predicate must be used with the arity of its mapping.
 */
internal class SchemaRewriter(
    private val schemas: Map<String, PredicateSchema>,
    /** Names usable as navigation roots (input aliases and predicates) to predicates. */
    private val roots: Map<String, String>,
    private val mapper: Mapper,
) {
    private val auxiliary = ArrayList<Statement>()
    private val navigations = HashMap<List<String>, Atom>()

    context(_: Raise<KaspError>)
    fun rewrite(program: Program): Program {
        val rewritten = program.statements.map { statement(it) }
        val result = Program(rewritten + auxiliary)
        validateArities(result)
        return result
    }

    context(_: Raise<KaspError>)
    private fun statement(st: Statement): Statement {
        var fresh = 0
        val anonymous = { Term.Var("_n${++fresh}") }
        return st.mapAtoms(inHead = { atom(it, head = true, anonymous) }, inBody = { atom(it, head = false, anonymous) })
    }

    context(_: Raise<KaspError>)
    private fun atom(a: Atom, head: Boolean, anonymous: () -> Term): Atom = when {
        a.isNavigation -> {
            if (head) navigationInHead(a)
            navigation(a)
        }
        a.isNamed -> named(a, head, anonymous)
        else -> a
    }

    context(_: Raise<KaspError>)
    private fun named(a: Atom, head: Boolean, anonymous: () -> Term): Atom {
        val schema = schemas[a.predicate] ?: raise(KaspError.UnknownSchema(a.predicate))
        val args = arrayOfNulls<Term>(schema.arity)
        a.names!!.forEachIndexed { i, name ->
            val idx = schema.columns.indexOf(name)
            if (idx < 0) raise(KaspError.UnknownColumn(a.predicate, name, schema.columns))
            args[idx] = a.args[i]
        }
        return Atom(
            a.predicate,
            args.mapIndexed { i, t ->
                t ?: when {
                    !head -> anonymous()
                    i in schema.generatedColumns -> GENERATED_VALUE
                    else -> raise(
                        KaspError.MappingError(a.predicate, "column '${schema.columns[i]}' must be given in the head atom $a"),
                    )
                }
            },
        )
    }

    // ------------------------------------------------------------------------------------------
    // Navigation of associations: [root.p1.p2...](args)
    // ------------------------------------------------------------------------------------------

    context(_: Raise<KaspError>)
    private fun navigation(a: Atom): Atom {
        val path = a.path!!
        val aux = navigations.getOrPut(path) { defineNavigation(path) }
        if (aux.args.size != a.args.size) {
            raise(KaspError.ArityMismatch("[${path.joinToString(".")}]", aux.args.size, a.args.size, a.toString()))
        }
        return Atom(aux.predicate, a.args)
    }

    context(_: Raise<KaspError>)
    private fun defineNavigation(path: List<String>): Atom {
        val pathText = "[${path.joinToString(".")}]"
        fun fail(detail: String): Nothing = raise(KaspError.MappingError(pathText, detail))

        val rootPredicate = roots[path.first()] ?: raise(KaspError.UnknownSchema(path.first()))
        val root = schemas[rootPredicate]?.mapping ?: fail("'${path.first()}' is not mapped to a class")
        if (!root.isEntity) fail("navigation must start from an entity (a class with an @AspId)")

        var counter = 0
        fun fresh(): Term = Term.Var("Nav${counter++}")
        val body = ArrayList<Literal>()

        val rootArgs = List(root.arity) { fresh() }
        body += AtomLiteral(Atom(rootPredicate, rootArgs))
        val outKey = root.keyColumns.map { rootArgs[it] }

        var current: ClassMapping? = root
        var currentPredicate = rootPredicate
        var currentKey = outKey
        var currentArgs: List<Term>? = rootArgs
        var values: List<Term>? = null

        fun ownerArgs(m: ClassMapping): List<Term> = currentArgs ?: run {
            val args = MutableList(m.arity) { fresh() }
            m.keyColumns.forEachIndexed { i, c -> args[c] = currentKey[i] }
            body += AtomLiteral(Atom(currentPredicate, args))
            currentArgs = args
            args
        }

        for (step in path.drop(1)) {
            val m = current ?: fail("cannot navigate past a basic value at '$step'")
            val field = m.fields.firstOrNull { it.name == step }
                ?: m.fields.firstOrNull { it is FieldMapping.Association && it.association.predicate == step }
                ?: raise(KaspError.UnknownColumn(m.predicate, step, m.fields.map { it.name }))
            when (field) {
                is FieldMapping.Association -> {
                    val assoc = field.association
                    val elementVars = List(assoc.columns.size - assoc.ownerKeySize) { fresh() }
                    body += AtomLiteral(Atom(assoc.predicate, currentKey + elementVars))
                    val element = assoc.element
                    if (assoc.kind != CollectionKind.MAP && element is ValueShape.Entity) {
                        val target = mapper.mapping(element.kClass)
                        current = target
                        currentPredicate = target.predicate
                        currentKey = elementVars
                        currentArgs = null
                    } else {
                        values = elementVars
                        current = null
                    }
                }
                is FieldMapping.Reference -> {
                    val args = ownerArgs(m)
                    val target = mapper.mapping(field.target)
                    current = target
                    currentPredicate = target.predicate
                    currentKey = args.subList(field.offset, field.offset + field.keySize)
                    currentArgs = null
                }
                is FieldMapping.Basic -> {
                    values = listOf(ownerArgs(m)[field.column]); current = null
                }
                is FieldMapping.Embedded -> {
                    values = ownerArgs(m).subList(field.offset, field.offset + field.mapping.arity); current = null
                }
                is FieldMapping.Transient -> fail("'$step' is transient")
            }
        }
        val head = Atom("${AUX_PREFIX}nav${navigations.size + 1}", outKey + (values ?: currentKey))
        auxiliary += Rule(Disjunction(listOf(head)), body)
        return head
    }

    // ------------------------------------------------------------------------------------------

    /** Every use of a mapped predicate must have the arity of its mapping; all violations are reported. */
    context(raise: Raise<KaspError>)
    private fun validateArities(program: Program) {
        val uses = program.statements.flatMap { st -> st.atoms().map { (atom, _) -> st to atom } }
        raise.forEachAccumulating(uses, KaspError::plus) { (st, atom) ->
            schemas[atom.predicate]?.let { schema ->
                ensure(atom.args.size == schema.arity) {
                    KaspError.ArityMismatch(atom.predicate, schema.arity, atom.args.size, st.toString())
                }
            }
        }
    }
}

/** [st] with [inHead] applied to the atoms of its head and [inBody] to all others. */
private fun Statement.mapAtoms(inHead: (Atom) -> Atom, inBody: (Atom) -> Atom): Statement {
    fun literals(ls: List<Literal>) = ls.map { it.mapAtoms(inBody) }
    return when (this) {
        is Rule -> Rule(
            when (val h = head) {
                null -> null
                is Disjunction -> Disjunction(h.atoms.map(inHead))
                is Choice -> h.copy(elements = h.elements.map { ChoiceElement(inHead(it.atom), literals(it.condition)) })
            },
            literals(body),
        )
        is WeakConstraint -> copy(body = literals(body))
        is ShowDirective -> this
    }
}

context(_: Raise<KaspError>)
private fun navigationInHead(a: Atom): Nothing = raise(KaspError.MappingError(a.toString(), "navigation atoms cannot occur in rule heads"))

/**
 * [st] as the checks before grounding see it after [SchemaRewriter], whatever the schemas are: a named atom
 * is the atom of the terms it gives (the last one of a column named twice), a navigation atom in a body the
 * atom of its arguments. The rewriter only adds anonymous variables or constants for the columns left out,
 * and defines the path by a rule of its own, so it binds and needs the same variables. A navigation atom in a
 * head is an error with any schemas.
 */
context(_: Raise<KaspError>)
internal fun withoutSchemas(st: Statement): Statement = st.mapAtoms(
    inHead = { a -> if (a.isNavigation) navigationInHead(a) else a.positional() },
    inBody = { a -> if (a.isNavigation) Atom("${AUX_PREFIX}nav", a.args) else a.positional() },
)

private fun Atom.positional(): Atom =
    if (names == null) this else Atom(predicate, names.indices.associateBy { names[it] }.values.sorted().map { args[it] })
