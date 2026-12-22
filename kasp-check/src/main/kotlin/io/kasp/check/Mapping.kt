package io.kasp.check

/**
 * The classes and types that kasp's `Mapper` reads with kotlin-reflect, as the compiler shows them. A
 * [ClassModel] or [TypeModel] that the compiler cannot show as kotlin-reflect would see it is [Unknown]: then
 * no check depends on it.
 */
internal sealed interface TypeModel {
    /** A type whose classifier is a class (`KType.classifier is KClass`), with its [arguments] (null: a star). */
    data class Class(val cls: ClassModel, val arguments: List<TypeModel?>) : TypeModel

    /** A type whose classifier is not a class: a type parameter of the class that declares the property. */
    data object NotAClass : TypeModel

    /** A type the plug-in cannot read as kotlin-reflect would. */
    data class Unknown(val reason: String) : TypeModel
}

/** An annotation by its class id (`io/kasp/mapping/AspId`) and the String values of its arguments that are given. */
internal data class AnnotationModel(val classId: String, val strings: Map<String, String> = emptyMap())

/**
 * A class as `Mapper` reads it. [id] is the class id (`demo/Person`, `kotlin/collections/List`), [supertypes]
 * the ids of all its supertypes, itself included. Its [members], read when needed (a class may refer to itself):
 * the annotations of the class, its primary constructor (null if it has none), and, if the plug-in cannot read
 * them as kotlin-reflect does, why not.
 */
internal class ClassModel(
    val id: String,
    val simpleName: String?,
    val isEnum: Boolean,
    val isArray: Boolean,
    supertypes: () -> Set<String>,
    members: () -> Members,
) {
    constructor(
        id: String,
        simpleName: String?,
        supertypes: Set<String>,
        annotations: List<AnnotationModel> = emptyList(),
        constructor: List<ParameterModel>? = emptyList(),
        isEnum: Boolean = false,
        isArray: Boolean = false,
        unknown: String? = null,
    ) : this(id, simpleName, isEnum, isArray, { supertypes + id }, { Members(annotations, constructor, unknown) })

    class Members(val annotations: List<AnnotationModel>, val constructor: List<ParameterModel>?, val unknown: String? = null)

    val supertypes: Set<String> by lazy(supertypes)
    private val members: Members by lazy(members)
    val annotations: List<AnnotationModel> get() = members.annotations
    val constructor: List<ParameterModel>? get() = members.constructor
    val unknown: String? get() = members.unknown

    /** The qualified name, as `KClass.qualifiedName` gives it, for messages. */
    val qualifiedName: String get() = id.replace('/', '.')

    fun isSubclassOf(classId: String): Boolean = classId in supertypes

    override fun toString(): String = id
}

/**
 * A parameter of a primary constructor: its [name], [type], its own [annotations] and, if a property of its
 * class has its name ([property]), those of the property, its backing field and its getter.
 */
internal class ParameterModel(
    val name: String,
    val type: TypeModel,
    val annotations: List<AnnotationModel>,
    val property: List<AnnotationModel>?,
)

/**
 * A schema that a declaration gives a predicate: its [columns] and the [generated] key columns of an entity. Two
 * registrations are equal if their columns are; [mapping], the class mapping a navigation path starts from (null if
 * the schema is not a class's: a basic value, a map, an association, `schema(...)`), is not compared.
 */
internal data class Registration(val predicate: String, val columns: List<String>, val generated: Set<Int>) {
    constructor(predicate: String, columns: List<String>, generated: Set<Int>, mapping: MappingModel.ClassMapping?) :
        this(predicate, columns, generated) {
        this.mapping = mapping
    }

    var mapping: MappingModel.ClassMapping? = null
        private set

    val arity: Int get() = columns.size
}

/** What a mapping computation gives: known, certain to fail with a `MappingError`, or unknown. */
internal sealed interface Mapped<out T> {
    data class Known<T>(val value: T) : Mapped<T>
    data class Fails(val message: String) : Mapped<Nothing>
    data class Unknown(val reason: String) : Mapped<Nothing>
}

/**
 * The column computation of kasp's `Mapper` (the default one, with the built-in codecs) and of
 * `AspModule.collectSchemas`, over [ClassModel]s instead of classes. It follows `Mapper` step by step, so
 * that the comparison test can hold the two together; where `Mapper` would not finish (it recurses without
 * end through some cycles of keys) or reads something the model does not have, the result is unknown.
 */
internal class MappingModel {
    private class Fail(message: String) : Exception(message, null, false, false)
    private class Unsure(message: String) : Exception(message, null, false, false)

    private val inProgress = HashSet<String>()
    private val keysInProgress = HashSet<String>()
    private val mappings = HashMap<String, ClassMapping>()
    private val keys = HashMap<String, List<String>>()

    /** A class mapping, as far as the checks need it. */
    class ClassMapping(
        val cls: ClassModel,
        val predicate: String,
        val columns: List<String>,
        val keyColumns: List<Int>,
        val isEntity: Boolean,
        val fields: List<Field>,
    )

    /** A constructor parameter as `Mapper` maps it (`FieldMapping`), by its [name]. */
    sealed interface Field {
        val name: String

        data class Basic(override val name: String, val column: Int) : Field
        data class Reference(override val name: String, val target: ClassModel, val keySize: Int) : Field
        data class Embedded(override val name: String, val mapping: ClassMapping) : Field

        /** [ownerKeySize] of the [columns] are the owner's key; [isMap] for a `Map` property, whose [key] is not null. */
        data class Association(
            override val name: String,
            val predicate: String,
            val columns: List<String>,
            val element: Shape,
            val key: Shape?,
            val ownerKeySize: Int,
            val isMap: Boolean,
        ) : Field

        data class Transient(override val name: String) : Field
    }

    sealed interface Shape {
        fun columns(prefix: String): List<String>

        data object Basic : Shape {
            override fun columns(prefix: String): List<String> = listOf(prefix)
        }

        data class Entity(val cls: ClassModel, val key: List<String>, val predicate: String) : Shape {
            override fun columns(prefix: String): List<String> = if (key.size == 1) listOf(predicate) else key.map { "$predicate.$it" }
        }

        data class Embedded(val mapping: ClassMapping) : Shape {
            override fun columns(prefix: String): List<String> = mapping.columns
        }
    }

    /**
     * The schemas that `AspModule.collectSchemas` registers for an input or output of [predicate] whose type
     * (`typeOf<Iterable<T>>()`, `typeOf<T>()`, ...) is [type], in the order it registers them.
     */
    fun registrations(predicate: String, type: TypeModel): Mapped<List<Registration>> = attempt {
        val out = ArrayList<Registration>()
        registerType(predicate, type, out, HashSet())
        out
    }

    /** The schema of `input(predicate, values: Map<K, V>)`, whose type is `typeOf<Map<K, V>>()`. */
    fun mapRegistrations(predicate: String, key: TypeModel, value: TypeModel): Mapped<List<Registration>> = attempt {
        listOf(Registration(predicate, columnsOf(key, "key") + columnsOf(value, "value"), emptySet()))
    }

    /** The mapping of [cls], `Mapper.mapping(cls)`. */
    fun mappingOf(cls: ClassModel): Mapped<ClassMapping> = attempt { mapping(cls) }

    /** The predicate of `input(values)`, `Mapper.predicateOf(T::class)`. */
    fun predicateOf(type: TypeModel): Mapped<String> = attempt {
        when (type) {
            is TypeModel.Class -> predicateOf(type.cls)
            else -> throw Unsure("the class of the input is not known")
        }
    }

    private fun <T> attempt(block: () -> T): Mapped<T> = try {
        Mapped.Known(block())
    } catch (e: Fail) {
        Mapped.Fails(e.message!!)
    } catch (e: Unsure) {
        Mapped.Unknown(e.message!!)
    }

    // ------------------------------------------------------------------------------------------
    // AspModule.collectSchemas
    // ------------------------------------------------------------------------------------------

    private fun registerType(predicate: String, type: TypeModel, out: MutableList<Registration>, visited: MutableSet<String>) {
        val t = when (type) {
            is TypeModel.Class -> type
            is TypeModel.NotAClass -> return
            is TypeModel.Unknown -> throw Unsure(type.reason)
        }
        val cls = t.cls
        when {
            cls.isSubclassOf(MAP) -> {
                val k = argument(t, 0) ?: return
                val v = argument(t, 1) ?: return
                out += Registration(predicate, columnsOf(k, "key") + columnsOf(v, "value"), emptySet())
            }
            cls.isSubclassOf(ITERABLE) || cls.isArray -> argument(t, 0)?.let { registerType(predicate, it, out, visited) }
            isBasic(cls) -> out += Registration(predicate, listOf("value"), emptySet())
            else -> registerClass(predicate, mapping(cls), out, visited)
        }
    }

    private fun argument(t: TypeModel.Class, i: Int): TypeModel? = t.arguments.getOrNull(i)?.also {
        if (it is TypeModel.Unknown) throw Unsure(it.reason)
    }

    private fun registerClass(predicate: String, m: ClassMapping, out: MutableList<Registration>, visited: MutableSet<String>) {
        out += Registration(predicate, m.columns, if (m.isEntity) m.keyColumns.toSet() else emptySet(), m)
        if (!visited.add(m.cls.id)) return
        fun entity(cls: ClassModel) {
            val target = mapping(cls)
            registerClass(target.predicate, target, out, visited)
        }
        fun shape(s: Shape?) {
            when (s) {
                is Shape.Entity -> entity(s.cls)
                is Shape.Embedded -> s.mapping.fields.filterIsInstance<Field.Reference>().forEach { entity(it.target) }
                else -> Unit
            }
        }
        for (f in m.fields) when (f) {
            is Field.Reference -> entity(f.target)
            is Field.Embedded -> shape(Shape.Embedded(f.mapping))
            is Field.Association -> {
                out += Registration(f.predicate, f.columns, emptySet())
                shape(f.element)
                shape(f.key)
            }
            is Field.Basic, is Field.Transient -> Unit
        }
    }

    private fun columnsOf(type: TypeModel, prefix: String): List<String> {
        if (type is TypeModel.Unknown) throw Unsure(type.reason)
        val t = type as? TypeModel.Class ?: return listOf(prefix)
        if (isBasic(t.cls)) return listOf(prefix)
        return shapeOf(t).columns(prefix)
    }

    // ------------------------------------------------------------------------------------------
    // Mapper
    // ------------------------------------------------------------------------------------------

    private fun known(cls: ClassModel): ClassModel = cls.also { c -> c.unknown?.let { throw Unsure("${c.id}: $it") } }

    private fun isBasic(cls: ClassModel): Boolean = cls.id in BASIC || cls.isEnum || cls.supertypes.any { it in BASIC }

    private fun predicateOf(cls: ClassModel): String =
        classPredicate(known(cls)) ?: cls.simpleName?.replaceFirstChar { it.lowercase() } ?: throw Unsure("${cls.id} has no simple name")

    private fun mapping(cls: ClassModel, visiting: Set<String> = emptySet()): ClassMapping {
        // The key of an entity is mapped with the entity as visiting (keyColumnsOf). kasp's Mapper then returns the
        // entity's mapping if it has made it before, and fails if not: what it has made depends on what ran before.
        if (cls.id in visiting && cls.id !in inProgress) throw Unsure("whether kasp's Mapper maps the key of ${cls.id} depends on what it mapped before")
        mappings[cls.id]?.let { return it }
        if (cls.id in inProgress && cls.id !in visiting) throw Unsure("kasp's Mapper does not finish on ${cls.id}")
        inProgress += cls.id
        try {
            return buildMapping(cls, visiting).also { mappings[cls.id] = it }
        } finally {
            inProgress -= cls.id
        }
    }

    private fun buildMapping(cls: ClassModel, visiting: Set<String>): ClassMapping {
        known(cls)
        fun fail(detail: String): Nothing = throw Fail("cannot map ${cls.qualifiedName}: $detail")

        if (cls.id in visiting) fail("recursive type definitions are not supported (cycle through embedded values)")
        if (isBasic(cls)) fail("basic types have no class mapping")
        val ctor = cls.constructor ?: fail("a primary constructor is required")
        val entity = ctor.any { p -> annotationsOf(p).isId() }

        val fields = ArrayList<Field>()
        val columns = ArrayList<String>()
        val idColumns = ArrayList<Int>()
        val pending = ArrayList<Pair<Int, ParameterModel>>()

        for (p in ctor) {
            val anns = annotationsOf(p)
            if (anns.isTransient()) {
                fields += Field.Transient(p.name)
                continue
            }
            if (p.property == null) fail("constructor parameter '${p.name}' is not a property")
            val column = anns.columnName() ?: p.name
            val isId = anns.isId()
            val type = when (val t = p.type) {
                is TypeModel.Class -> t
                is TypeModel.NotAClass -> fail("property '${p.name}' has an unsupported type")
                is TypeModel.Unknown -> throw Unsure(t.reason)
            }
            val pc = type.cls
            when {
                anns.isAssociation() || pc.isSubclassOf(COLLECTION) || pc.isSubclassOf(MAP) -> {
                    if (!anns.isAssociation()) {
                        fail("collection-valued property '${p.name}' needs @AspAssociation (or a JPA association annotation)")
                    }
                    if (!entity) fail("property '${p.name}': only entities (classes with an @AspId) can own associations")
                    pending += fields.size to p
                    fields += Field.Transient(p.name) // replaced below
                }
                isBasic(pc) -> {
                    if (isId) idColumns += columns.size
                    fields += Field.Basic(p.name, columns.size)
                    columns += column
                }
                keyColumnsOf(pc) != null -> {
                    val key = keyColumnsOf(pc)!!
                    val offset = columns.size
                    if (isId) idColumns += offset until offset + key.size
                    columns += if (key.size == 1) listOf(column) else key.map { "$column.$it" }
                    fields += Field.Reference(p.name, pc, key.size)
                }
                else -> {
                    val sub = mapping(pc, visiting + cls.id)
                    if (sub.fields.any { it is Field.Association }) fail("embedded value '${p.name}' cannot own associations")
                    val offset = columns.size
                    if (isId) idColumns += offset until offset + sub.columns.size
                    columns += sub.columns.map { "$column.$it" }
                    fields += Field.Embedded(p.name, sub)
                }
            }
        }

        val predicate = predicateOf(cls)
        for ((index, p) in pending) {
            fields[index] = association(cls, predicate, p, annotationsOf(p), idColumns.map { columns[it] }, visiting)
        }
        return ClassMapping(cls, predicate, columns, if (entity) idColumns else columns.indices.toList(), entity, fields)
    }

    private fun association(
        owner: ClassModel,
        ownerPredicate: String,
        p: ParameterModel,
        anns: List<AnnotationModel>,
        ownerKey: List<String>,
        visiting: Set<String>,
    ): Field.Association {
        val type = p.type as TypeModel.Class
        val predicate = anns.associationPredicate()?.takeIf { it.isNotEmpty() } ?: p.name
        val ownerColumns = if (ownerKey.size == 1) listOf(ownerPredicate) else ownerKey.map { "$ownerPredicate.$it" }
        fun argument(i: Int): TypeModel = when (val a = type.arguments.getOrNull(i)) {
            null -> throw Fail("cannot map ${owner.qualifiedName}: property '${p.name}' needs a concrete element type")
            is TypeModel.Unknown -> throw Unsure(a.reason)
            else -> a
        }
        return if (type.cls.isSubclassOf(MAP)) {
            val key = shapeOf(argument(0), visiting + owner.id)
            val value = shapeOf(argument(1), visiting + owner.id)
            Field.Association(p.name, predicate, ownerColumns + key.columns("key") + value.columns("value"), value, key, ownerKey.size, isMap = true)
        } else {
            val element = shapeOf(argument(0), visiting + owner.id)
            Field.Association(p.name, predicate, ownerColumns + element.columns(p.name), element, null, ownerKey.size, isMap = false)
        }
    }

    private fun shapeOf(type: TypeModel, visiting: Set<String> = emptySet()): Shape {
        val t = when (type) {
            is TypeModel.Class -> type
            is TypeModel.NotAClass -> throw Fail("cannot map $type: unsupported type")
            is TypeModel.Unknown -> throw Unsure(type.reason)
        }
        val cls = t.cls
        if (isBasic(cls)) return Shape.Basic
        keyColumnsOf(cls)?.let { return Shape.Entity(cls, it, predicateOf(cls)) }
        if (cls.isSubclassOf(COLLECTION) || cls.isSubclassOf(MAP)) throw Fail("cannot map ${cls.qualifiedName}: nested collections are not supported")
        return Shape.Embedded(mapping(cls, visiting))
    }

    private fun keyColumnsOf(cls: ClassModel): List<String>? {
        if (isBasic(cls) || cls.isSubclassOf(COLLECTION) || cls.isSubclassOf(MAP)) return null
        val key = keys[cls.id] ?: run {
            val ctor = known(cls).constructor ?: return null
            if (!keysInProgress.add(cls.id)) throw Unsure("kasp's Mapper does not finish on the key of ${cls.id}")
            try {
                ctor.flatMap { p ->
                    val anns = annotationsOf(p)
                    val column = anns.columnName() ?: p.name
                    when (val t = p.type) {
                        is TypeModel.Unknown -> if (anns.isId()) throw Unsure(t.reason) else emptyList()
                        is TypeModel.NotAClass -> emptyList()
                        is TypeModel.Class -> when {
                            !anns.isId() -> emptyList()
                            isBasic(t.cls) -> listOf(column)
                            // A key that cannot be mapped is not a key; the mapping of the class reports why. It is
                            // mapped as by a Mapper that has mapped nothing, which reaches the entity if anything can.
                            else -> fresh {
                                try {
                                    mapping(t.cls, setOf(cls.id)).columns.map { "$column.$it" }
                                } catch (_: Fail) {
                                    emptyList()
                                }
                            }
                        }
                    }
                }.also { keys[cls.id] = it }
            } finally {
                keysInProgress -= cls.id
            }
        }
        return key.ifEmpty { null }
    }

    /**
     * [block] with no class mappings made yet, as for a new `Mapper`: one made before stops the walk through
     * embedded values, so a cycle back to the class whose key is mapped would go unseen. The mappings made stay.
     */
    private fun <T> fresh(block: () -> T): T {
        val made = HashMap(mappings)
        mappings.clear()
        try {
            return block()
        } finally {
            mappings.putAll(made)
        }
    }

    // ------------------------------------------------------------------------------------------
    // Annotations (kasp's, and JPA's by name)
    // ------------------------------------------------------------------------------------------

    private fun annotationsOf(p: ParameterModel): List<AnnotationModel> = p.annotations + p.property.orEmpty()

    private fun AnnotationModel.named(vararg simpleNames: String): Boolean =
        simpleNames.any { classId == "jakarta/persistence/$it" || classId == "javax/persistence/$it" }

    private fun AnnotationModel.string(name: String): String? = strings[name]?.takeIf { it.isNotEmpty() }

    private fun List<AnnotationModel>.isId() = any { it.classId == ASP_ID || it.named("Id", "EmbeddedId") }
    private fun List<AnnotationModel>.isTransient() = any { it.classId == ASP_TRANSIENT || it.named("Transient") }
    private fun List<AnnotationModel>.isAssociation() =
        any { it.classId == ASP_ASSOCIATION || it.named("OneToMany", "ManyToMany", "ElementCollection") }

    private fun List<AnnotationModel>.columnName(): String? =
        firstOrNull { it.classId == ASP_COLUMN }?.let { it.strings["name"] ?: throw Unsure("the name of @AspColumn is not known") }
            ?: firstOrNull { it.named("Column") }?.string("name")

    private fun List<AnnotationModel>.associationPredicate(): String? =
        firstOrNull { it.classId == ASP_ASSOCIATION }?.string("predicate")
            ?: firstOrNull { it.named("JoinTable", "CollectionTable") }?.string("name")

    private fun classPredicate(cls: ClassModel): String? =
        cls.annotations.firstOrNull { it.classId == ASP_PREDICATE }?.let { it.strings["name"] ?: throw Unsure("the name of @AspPredicate is not known") }
            ?: cls.annotations.firstOrNull { it.named("Table") }?.string("name")
            ?: cls.annotations.firstOrNull { it.named("Entity") }?.string("name")

    companion object {
        const val ASP_ID = "io/kasp/mapping/AspId"
        const val ASP_TRANSIENT = "io/kasp/mapping/AspTransient"
        const val ASP_COLUMN = "io/kasp/mapping/AspColumn"
        const val ASP_ASSOCIATION = "io/kasp/mapping/AspAssociation"
        const val ASP_PREDICATE = "io/kasp/mapping/AspPredicate"
        const val COLLECTION = "kotlin/collections/Collection"
        const val MAP = "kotlin/collections/Map"
        const val ITERABLE = "kotlin/collections/Iterable"

        /** The annotations the mapping reads, by class id; the plug-in reads only these. */
        val ANNOTATIONS: Set<String> = setOf(ASP_ID, ASP_TRANSIENT, ASP_COLUMN, ASP_ASSOCIATION, ASP_PREDICATE) +
            listOf("Id", "EmbeddedId", "Transient", "OneToMany", "ManyToMany", "ElementCollection", "Column", "JoinTable", "CollectionTable", "Table", "Entity")
                .flatMap { listOf("jakarta/persistence/$it", "javax/persistence/$it") }

        /** The classes with a built-in codec (`BuiltinCodecs.all`), by class id: their values are one term. */
        val BASIC: Set<String> = setOf(
            "kotlin/String", "kotlin/Int", "kotlin/Long", "kotlin/Short", "kotlin/Byte", "kotlin/Boolean", "kotlin/Char",
            "java/math/BigInteger", "kotlin/Double", "kotlin/Float", "java/math/BigDecimal", "java/time/LocalDate",
            "java/time/LocalDateTime", "java/time/LocalTime", "java/time/Instant", "java/util/UUID", "java/net/URI",
            "io/kasp/syntax/Term", "io/kasp/syntax/Term.Num", "io/kasp/syntax/Term.Sym", "io/kasp/syntax/Term.Str",
        )
    }
}
