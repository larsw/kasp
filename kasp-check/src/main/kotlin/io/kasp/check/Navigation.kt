package io.kasp.check

import io.kasp.KaspError
import io.kasp.check.MappingModel.ClassMapping
import io.kasp.check.MappingModel.Field
import io.kasp.check.MappingModel.Shape

/**
 * The navigation atoms of a module text, `[root.step.step](args)` in a rule body, as kasp's `SchemaRewriter`
 * defines them (`defineNavigation`) over [MappingModel]'s class mappings: the root names an input (its predicate
 * or alias) or a mapped class's predicate, whose winning schema must be an entity's; each step is a property of
 * the class reached so far, or the predicate of one of its associations; and the atom has the key of the root and
 * the key or the columns of what the path ends at as arguments.
 */
internal object Navigation {
    /** What a navigation root stands for when the module is solved, as far as certain. */
    sealed interface Root {
        /** No input, alias or mapped class has the name: kasp raises `UnknownSchema`. */
        data object Missing : Root

        /** The name stands for a predicate whose schema is not a class's (a basic value, a map, `schema(...)`). */
        data object NotMapped : Root

        /** The name stands for a predicate whose schema is the class mapping [mapping]. */
        data class Mapped(val mapping: ClassMapping) : Root

        /** Not certain. */
        data object Unknown : Root
    }

    /** What kasp makes of a navigation atom: its error and the index of the path step it is about (-1: the arguments). */
    sealed interface Result {
        /** The path is defined and the atom has its arity. */
        data object Fine : Result

        data class Error(val error: KaspError, val step: Int) : Result

        /** Not certain: a class on the path whose mapping the plug-in does not know. */
        data object Unknown : Result
    }

    /**
     * The result for the navigation atom [atom] with [path] and [arity] arguments, from [root]; [mapping] gives the
     * mapping of a class a reference or an association leads to.
     */
    fun check(path: List<String>, arity: Int, atom: String, root: Root, mapping: (ClassModel) -> Mapped<ClassMapping>): Result {
        val text = "[${path.joinToString(".")}]"
        fun error(detail: String, step: Int) = Result.Error(KaspError.MappingError(text, detail), step)
        val start = when (root) {
            Root.Missing -> return Result.Error(KaspError.UnknownSchema(path.first()), 0)
            Root.NotMapped -> return error("'${path.first()}' is not mapped to a class", 0)
            Root.Unknown -> return Result.Unknown
            is Root.Mapped -> root.mapping
        }
        if (!start.isEntity) return error("navigation must start from an entity (a class with an @AspId)", 0)
        fun target(cls: ClassModel): ClassMapping? = (mapping(cls) as? Mapped.Known)?.value

        var current: ClassMapping? = start
        var keySize = start.keyColumns.size
        var values: Int? = null
        for (i in 1 until path.size) {
            val step = path[i]
            val m = current ?: return error("cannot navigate past a basic value at '$step'", i)
            val field = m.fields.firstOrNull { it.name == step }
                ?: m.fields.firstOrNull { it is Field.Association && it.predicate == step }
                ?: return Result.Error(KaspError.UnknownColumn(m.predicate, step, m.fields.map { it.name }), i)
            when (field) {
                is Field.Association -> {
                    val size = field.columns.size - field.ownerKeySize
                    val element = field.element
                    if (!field.isMap && element is Shape.Entity) {
                        current = target(element.cls) ?: return Result.Unknown
                        keySize = size
                    } else {
                        values = size
                        current = null
                    }
                }
                is Field.Reference -> {
                    current = target(field.target) ?: return Result.Unknown
                    keySize = field.keySize
                }
                is Field.Basic -> {
                    values = 1
                    current = null
                }
                is Field.Embedded -> {
                    values = field.mapping.columns.size
                    current = null
                }
                is Field.Transient -> return error("'$step' is transient", i)
            }
        }
        val expected = start.keyColumns.size + (values ?: keySize)
        return if (expected == arity) Result.Fine else Result.Error(KaspError.ArityMismatch(text, expected, arity, atom), -1)
    }
}
