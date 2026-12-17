package io.kasp.mapping

import arrow.core.raise.Raise
import arrow.core.raise.context.ensureNotNull
import arrow.core.raise.context.raise
import arrow.core.raise.recover
import io.kasp.KaspError
import io.kasp.syntax.Term
import java.util.concurrent.ConcurrentHashMap
import kotlin.reflect.KCallable
import kotlin.reflect.KClass
import kotlin.reflect.KFunction
import kotlin.reflect.KParameter
import kotlin.reflect.KProperty1
import kotlin.reflect.KType
import kotlin.reflect.full.isSubclassOf
import kotlin.reflect.full.memberProperties
import kotlin.reflect.full.primaryConstructor
import kotlin.reflect.jvm.isAccessible
import kotlin.reflect.jvm.javaField

/**
 * The object/fact mapping of JASP ("JASP-core ORM", extended with JPA-style annotations):
 *
 *  - values of basic types (strings, numbers, booleans, enums, dates, ...) map to one term;
 *  - any other class maps to one fact per object, with one argument per basic property, in
 *    primary-constructor order; nested value objects are embedded (their columns inlined);
 *  - classes with an [AspId] are *entities*: other objects refer to them by key, and their
 *    collection/map properties map to associative predicates ([AspAssociation]).
 *
 * The number of arguments of a type `N` follows JASP's `A(N)`: 1 for basic types, the arity of
 * the element type for collections, and the sum over the fields otherwise.
 */
public class Mapper private constructor(private val codecs: Map<KClass<*>, TermCodec<*>>) {

    public class Builder internal constructor() {
        internal val codecs = LinkedHashMap<KClass<*>, TermCodec<*>>(BuiltinCodecs.all)

        /** Registers a codec for a custom basic type. */
        public fun <T : Any> codec(type: KClass<T>, codec: TermCodec<T>) {
            codecs[type] = codec
        }
    }

    public companion object {
        public val Default: Mapper = Mapper(BuiltinCodecs.all)

        public operator fun invoke(configure: Builder.() -> Unit): Mapper =
            Mapper(Builder().apply(configure).codecs.toMap())
    }

    private val mappings = ConcurrentHashMap<KClass<*>, ClassMapping>()
    private val enumCodecs = ConcurrentHashMap<KClass<*>, TermCodec<*>>()

    // ------------------------------------------------------------------------------------------
    // Basic values
    // ------------------------------------------------------------------------------------------

    @Suppress("UNCHECKED_CAST")
    internal fun codecFor(kClass: KClass<*>): TermCodec<Any>? {
        codecs[kClass]?.let { return it as TermCodec<Any> }
        if (kClass.java.isEnum) {
            return enumCodecs.getOrPut(kClass) {
                BuiltinCodecs.enumCodec(kClass.java as Class<out Enum<*>>)
            } as TermCodec<Any>
        }
        return codecs.entries.firstOrNull { kClass.isSubclassOf(it.key) }?.value as TermCodec<Any>?
    }

    internal fun isBasic(kClass: KClass<*>): Boolean = codecFor(kClass) != null

    /** Whether [types] are encoded by kasp's built-in codecs, not by a custom codec registered for them. */
    internal fun hasBuiltinCodecs(vararg types: KClass<*>): Boolean = types.all { codecs[it] === BuiltinCodecs.all[it] }

    /** Encodes a basic value (or `null`) as a term. */
    context(_: Raise<KaspError>)
    public fun encode(value: Any?): Term = when (value) {
        null -> NULL_TERM
        else -> ensureNotNull(codecFor(value::class)) {
            KaspError.MappingError(value::class.qualifiedName ?: "?", "not a basic type")
        }.encode(value)
    }

    /** The predicate name a class maps to by default (`::@` in JASP). */
    public fun predicateOf(kClass: KClass<*>): String =
        classPredicate(kClass) ?: kClass.simpleName!!.replaceFirstChar { it.lowercase() }

    // ------------------------------------------------------------------------------------------
    // Class mappings
    // ------------------------------------------------------------------------------------------

    context(_: Raise<KaspError>)
    internal fun mapping(kClass: KClass<*>, visiting: Set<KClass<*>> = emptySet()): ClassMapping =
        mappings[kClass] ?: buildMapping(kClass, visiting).also { mappings[kClass] = it }

    context(_: Raise<KaspError>)
    private fun buildMapping(kClass: KClass<*>, visiting: Set<KClass<*>>): ClassMapping {
        val typeName = kClass.qualifiedName ?: kClass.toString()
        fun fail(detail: String): Nothing = raise(KaspError.MappingError(typeName, detail))

        if (kClass in visiting) fail("recursive type definitions are not supported (cycle through embedded values)")
        if (isBasic(kClass)) fail("basic types have no class mapping")
        val ctor = kClass.primaryConstructor ?: fail("a primary constructor is required")
        ctor.makeAccessible()
        val properties = kClass.memberProperties.associateBy { it.name }
        val entity = ctor.parameters.any { p -> annotationsOf(p, properties[p.name]).isId() }

        val fields = ArrayList<FieldMapping>()
        val columns = ArrayList<String>()
        val idColumns = ArrayList<Int>()
        val pendingAssociations = ArrayList<Triple<KParameter, KProperty1<Any, *>, List<Annotation>>>()

        for (p in ctor.parameters) {
            val name = p.name ?: fail("constructor parameters must be named")
            @Suppress("UNCHECKED_CAST")
            val prop = properties[name] as KProperty1<Any, *>?
            val anns = annotationsOf(p, prop)
            if (anns.isTransient()) {
                fields += FieldMapping.Transient(name, p)
                continue
            }
            if (prop == null) fail("constructor parameter '$name' is not a property")
            prop.makeAccessible()
            val column = anns.columnName() ?: name
            val isId = anns.isId()
            val type = p.type
            val cls = type.classifier as? KClass<*> ?: fail("property '$name' has an unsupported type $type")

            when {
                anns.isAssociation() || cls.isSubclassOf(Collection::class) || cls.isSubclassOf(Map::class) -> {
                    if (!anns.isAssociation()) {
                        fail("collection-valued property '$name' needs @AspAssociation (or a JPA association annotation)")
                    }
                    if (!entity) fail("property '$name': only entities (classes with an @AspId) can own associations")
                    pendingAssociations += Triple(p, prop, anns)
                    fields += FieldMapping.Transient(name, p) // replaced below
                }
                isBasic(cls) -> {
                    if (isId) idColumns += columns.size
                    fields += FieldMapping.Basic(name, p, prop, columns.size, codecFor(cls)!!, type.isMarkedNullable, isId)
                    columns += column
                }
                keyColumnsOf(cls) != null -> {
                    val key = keyColumnsOf(cls)!!
                    val offset = columns.size
                    if (isId) idColumns += offset until offset + key.size
                    columns += if (key.size == 1) listOf(column) else key.map { "$column.$it" }
                    fields += FieldMapping.Reference(name, p, prop, offset, cls, key.size, type.isMarkedNullable, isId)
                }
                else -> {
                    val sub = mapping(cls, visiting + kClass)
                    if (sub.associations.isNotEmpty()) fail("embedded value '$name' cannot own associations")
                    val offset = columns.size
                    if (isId) idColumns += offset until offset + sub.arity
                    columns += sub.columns.map { "$column.$it" }
                    fields += FieldMapping.Embedded(name, p, prop, offset, sub, type.isMarkedNullable, isId)
                }
            }
        }

        val predicate = predicateOf(kClass)
        val associations = pendingAssociations.map { (p, prop, anns) ->
            val assoc = association(kClass, predicate, p, anns, idColumns.map { columns[it] }, visiting)
            val idx = fields.indexOfFirst { it.name == p.name }
            fields[idx] = FieldMapping.Association(p.name!!, p, prop, assoc)
            assoc
        }
        return ClassMapping(
            kClass = kClass,
            predicate = predicate,
            constructor = ctor,
            fields = fields,
            columns = columns,
            keyColumns = if (entity) idColumns else columns.indices.toList(),
            isEntity = entity,
            associations = associations,
        )
    }

    context(_: Raise<KaspError>)
    private fun association(
        owner: KClass<*>,
        ownerPredicate: String,
        p: KParameter,
        anns: List<Annotation>,
        ownerKey: List<String>,
        visiting: Set<KClass<*>>,
    ): AssociationMapping {
        val name = p.name!!
        val type = p.type
        val cls = type.classifier as KClass<*>
        val predicate = anns.associationPredicate()?.takeIf { it.isNotEmpty() } ?: name
        val ownerColumns = if (ownerKey.size == 1) listOf(ownerPredicate) else ownerKey.map { "$ownerPredicate.$it" }
        fun argument(i: Int): KType = type.arguments.getOrNull(i)?.type
            ?: raise(KaspError.MappingError(owner.qualifiedName ?: "?", "property '$name' needs a concrete element type"))
        return if (cls.isSubclassOf(Map::class)) {
            val key = shapeOf(argument(0), visiting + owner)
            val value = shapeOf(argument(1), visiting + owner)
            AssociationMapping(
                predicate, name, CollectionKind.MAP, ownerKey.size, value, key,
                ownerColumns + key.columns("key") + value.columns("value"),
            )
        } else {
            val kind = when {
                cls.isSubclassOf(Set::class) -> CollectionKind.SET
                cls.isSubclassOf(List::class) -> CollectionKind.LIST
                else -> CollectionKind.COLLECTION
            }
            val element = shapeOf(argument(0), visiting + owner)
            AssociationMapping(predicate, name, kind, ownerKey.size, element, null, ownerColumns + element.columns(name))
        }
    }

    /** How a (non-collection) value of [type] is represented as a sequence of terms. */
    context(_: Raise<KaspError>)
    internal fun shapeOf(type: KType, visiting: Set<KClass<*>> = emptySet()): ValueShape {
        val cls = ensureNotNull(type.classifier as? KClass<*>) { KaspError.MappingError(type.toString(), "unsupported type") }
        codecFor(cls)?.let { return ValueShape.Basic(it, type.isMarkedNullable, cls) }
        keyColumnsOf(cls)?.let { return ValueShape.Entity(cls, it, predicateOf(cls)) }
        if (cls.isSubclassOf(Collection::class) || cls.isSubclassOf(Map::class)) {
            raise(KaspError.MappingError(type.toString(), "nested collections are not supported"))
        }
        return ValueShape.Embedded(mapping(cls, visiting))
    }

    private val keyCache = ConcurrentHashMap<KClass<*>, List<String>>()

    /** Key column names of an entity class, or null if the class is not an entity. */
    internal fun keyColumnsOf(kClass: KClass<*>): List<String>? {
        if (isBasic(kClass) || kClass.isSubclassOf(Collection::class) || kClass.isSubclassOf(Map::class)) return null
        val key = keyCache.getOrPut(kClass) {
            val ctor = kClass.primaryConstructor ?: return null
            val properties = kClass.memberProperties.associateBy { it.name }
            ctor.parameters.flatMap { p ->
                val anns = annotationsOf(p, properties[p.name])
                val cls = p.type.classifier as? KClass<*>
                val column = anns.columnName() ?: p.name!!
                when {
                    !anns.isId() || cls == null -> emptyList()
                    isBasic(cls) -> listOf(column)
                    // A key that cannot be mapped is not a key; the mapping of kClass reports why.
                    else -> recover<KaspError, List<String>>({ mapping(cls, setOf(kClass)).columns.map { "$column.$it" } }) { emptyList() }
                }
            }
        }
        return key.ifEmpty { null }
    }

    // ------------------------------------------------------------------------------------------
    // Annotation discovery (kasp annotations, plus JPA annotations by name)
    // ------------------------------------------------------------------------------------------

    private fun annotationsOf(p: KParameter, prop: KProperty1<*, *>?): List<Annotation> = buildList {
        addAll(p.annotations)
        if (prop != null) {
            addAll(prop.annotations)
            prop.javaField?.annotations?.let { addAll(it) }
            addAll(prop.getter.annotations)
        }
    }

    private fun Annotation.named(vararg simpleNames: String): Boolean {
        val n = annotationClass.java.name
        return simpleNames.any { n == "jakarta.persistence.$it" || n == "javax.persistence.$it" }
    }

    private fun Annotation.stringAttribute(name: String): String? =
        runCatching { annotationClass.java.getMethod(name).invoke(this) as? String }.getOrNull()?.takeIf { it.isNotEmpty() }

    private fun List<Annotation>.isId() = any { it is AspId || it.named("Id", "EmbeddedId") }
    private fun List<Annotation>.isTransient() = any { it is AspTransient || it.named("Transient") }
    private fun List<Annotation>.isAssociation() =
        any { it is AspAssociation || it.named("OneToMany", "ManyToMany", "ElementCollection") }

    private fun List<Annotation>.columnName(): String? =
        filterIsInstance<AspColumn>().firstOrNull()?.name ?: firstOrNull { it.named("Column") }?.stringAttribute("name")

    private fun List<Annotation>.associationPredicate(): String? =
        filterIsInstance<AspAssociation>().firstOrNull()?.predicate?.takeIf { it.isNotEmpty() }
            ?: firstOrNull { it.named("JoinTable", "CollectionTable") }?.stringAttribute("name")

    private fun classPredicate(kClass: KClass<*>): String? =
        kClass.annotations.filterIsInstance<AspPredicate>().firstOrNull()?.name
            ?: kClass.annotations.firstOrNull { it.named("Table") }?.stringAttribute("name")
            ?: kClass.annotations.firstOrNull { it.named("Entity") }?.stringAttribute("name")
}

// ----------------------------------------------------------------------------------------------
// Mapping model
// ----------------------------------------------------------------------------------------------

internal class ClassMapping(
    val kClass: KClass<*>,
    val predicate: String,
    val constructor: KFunction<Any>,
    val fields: List<FieldMapping>,
    val columns: List<String>,
    /** Columns forming the key: the id columns of entities, all columns of value classes. */
    val keyColumns: List<Int>,
    val isEntity: Boolean,
    val associations: List<AssociationMapping>,
) {
    val arity: Int get() = columns.size
    val typeName: String get() = kClass.qualifiedName ?: kClass.toString()
}

internal sealed class FieldMapping(val name: String, val parameter: KParameter) {
    class Basic(
        name: String, parameter: KParameter, val property: KProperty1<Any, *>,
        val column: Int, val codec: TermCodec<Any>, val nullable: Boolean, val isId: Boolean,
    ) : FieldMapping(name, parameter)

    class Embedded(
        name: String, parameter: KParameter, val property: KProperty1<Any, *>,
        val offset: Int, val mapping: ClassMapping, val nullable: Boolean, val isId: Boolean,
    ) : FieldMapping(name, parameter)

    class Reference(
        name: String, parameter: KParameter, val property: KProperty1<Any, *>,
        val offset: Int, val target: KClass<*>, val keySize: Int, val nullable: Boolean, val isId: Boolean,
    ) : FieldMapping(name, parameter)

    class Association(
        name: String, parameter: KParameter, val property: KProperty1<Any, *>,
        val association: AssociationMapping,
    ) : FieldMapping(name, parameter)

    class Transient(name: String, parameter: KParameter) : FieldMapping(name, parameter)
}

internal enum class CollectionKind { SET, LIST, COLLECTION, MAP }

internal class AssociationMapping(
    val predicate: String,
    val property: String,
    val kind: CollectionKind,
    val ownerKeySize: Int,
    /** Element shape (the value shape for maps). */
    val element: ValueShape,
    /** Key shape, for maps only. */
    val key: ValueShape?,
    val columns: List<String>,
)

/** How one value is laid out as consecutive terms. */
internal sealed interface ValueShape {
    val size: Int
    fun columns(prefix: String): List<String>

    class Basic(val codec: TermCodec<Any>, val nullable: Boolean, val kClass: KClass<*>) : ValueShape {
        override val size: Int get() = 1
        override fun columns(prefix: String): List<String> = listOf(prefix)
    }

    class Entity(val kClass: KClass<*>, val key: List<String>, val predicate: String) : ValueShape {
        override val size: Int get() = key.size
        override fun columns(prefix: String): List<String> = if (key.size == 1) listOf(predicate) else key.map { "$predicate.$it" }
    }

    class Embedded(val mapping: ClassMapping) : ValueShape {
        override val size: Int get() = mapping.arity
        override fun columns(prefix: String): List<String> = mapping.columns
    }
}

/**
 * Makes a constructor or property accessible for reflection when the platform allows it; where
 * it does not, using the member later reports the problem as a mapping error.
 */
private fun KCallable<*>.makeAccessible() {
    try {
        isAccessible = true
    } catch (_: RuntimeException) {
        // Inaccessible: reported when the member is used.
    }
}
