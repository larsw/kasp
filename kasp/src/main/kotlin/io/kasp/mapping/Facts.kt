package io.kasp.mapping

import arrow.core.getOrElse
import arrow.core.raise.Raise
import arrow.core.raise.context.raise
import io.kasp.KaspError
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import java.util.Collections
import java.util.IdentityHashMap
import java.util.UUID
import kotlin.reflect.KClass
import kotlin.reflect.KParameter
import kotlin.reflect.KType
import kotlin.reflect.full.isSubclassOf

internal typealias EntityKey = Pair<KClass<*>, List<Term>>

/**
 * Builds facts from objects (JASP's `buildFacts`). Entities reachable through references and
 * associations are written to their own predicates as well ("cascade"), and every entity is
 * recorded in an identity map so references in answer sets resolve to the original objects.
 * [identity] may already have the entities of earlier inputs.
 */
internal class FactWriter(private val mapper: Mapper, val identity: HashMap<EntityKey, Any> = HashMap()) {
    val facts: LinkedHashSet<Atom> = LinkedHashSet()
    private val written: MutableSet<Any> = Collections.newSetFromMap(IdentityHashMap())
    private val associationsWritten: MutableSet<Any> = Collections.newSetFromMap(IdentityHashMap())

    /** Writes [value] (a single object, an iterable/array of objects, or a map) as facts of [predicate]. */
    context(_: Raise<KaspError>)
    fun input(predicate: String, value: Any?, type: KType) {
        val cls = type.classifier as? KClass<*>
        when (value) {
            is Map<*, *> if cls != null && cls.isSubclassOf(Map::class) -> {
                val keyShape = topShape(argument(type, 0))
                val valueShape = topShape(argument(type, 1))
                for ([k, v] in value) facts += Atom(predicate, encodeTop(keyShape, k) + encodeTop(valueShape, v))
            }

            is Iterable<*> if cls != null && cls.isSubclassOf(Iterable::class) -> {
                val shape = topShape(argument(type, 0))
                for (v in value) facts += Atom(predicate, encodeTop(shape, v))
            }

            is Array<*> -> {
                val shape = topShape(argument(type, 0))
                for (v in value) facts += Atom(predicate, encodeTop(shape, v))
            }

            else -> facts += Atom(predicate, encodeTop(topShape(type), value))
        }
    }

    context(_: Raise<KaspError>)

    private fun argument(type: KType, i: Int): KType =
        type.arguments.getOrNull(i)?.type ?: raise(KaspError.MappingError(type.toString(), "a concrete element type is required"))

    /** Top-level values are written with all their columns (entities included). */
    context(_: Raise<KaspError>)
    private fun topShape(type: KType): ValueShape {
        val cls = type.classifier as? KClass<*> ?: raise(KaspError.MappingError(type.toString(), "unsupported type"))
        mapper.codecFor(cls)?.let { return ValueShape.Basic(it, type.isMarkedNullable, cls) }
        return ValueShape.Embedded(mapper.mapping(cls))
    }

    context(_: Raise<KaspError>)

    private fun encodeTop(shape: ValueShape, value: Any?): List<Term> = when (shape) {
        is ValueShape.Embedded -> objectTerms(value, shape.mapping).also {
            if (value != null && shape.mapping.isEntity) {
                identity[shape.mapping.kClass to keyOf(value, shape.mapping)] = value
                writeAssociations(value, shape.mapping)
            }
        }
        else -> encode(shape, value)
    }

    context(_: Raise<KaspError>)

    private fun encode(shape: ValueShape, value: Any?): List<Term> = when (shape) {
        is ValueShape.Basic -> listOf(value?.let { shape.codec.encode(it) } ?: NULL_TERM)
        is ValueShape.Embedded -> objectTerms(value, shape.mapping)
        is ValueShape.Entity -> {
            if (value == null) {
                List(shape.size) { NULL_TERM }
            } else {
                val m = mapper.mapping(shape.kClass)
                cascade(value, m)
                keyOf(value, m)
            }
        }
    }

    /** All columns of [obj] according to [m]. */
    context(_: Raise<KaspError>)
    private fun objectTerms(obj: Any?, m: ClassMapping): List<Term> = when (obj) {
        null -> List(m.arity) { NULL_TERM }
        else -> m.fields.flatMap { f ->
            when (f) {
                is FieldMapping.Basic -> listOf(f.property.get(obj)?.let { f.codec.encode(it) } ?: NULL_TERM)
                is FieldMapping.Embedded -> objectTerms(f.property.get(obj), f.mapping)
                is FieldMapping.Reference -> f.property.get(obj)?.let { target ->
                    val tm = mapper.mapping(f.target)
                    cascade(target, tm)
                    keyOf(target, tm)
                } ?: List(f.keySize) { NULL_TERM }
                is FieldMapping.Association, is FieldMapping.Transient -> emptyList()
            }
        }
    }

    /** Key terms of an entity (only its id fields are visited, so cycles are harmless). */
    context(_: Raise<KaspError>)
    private fun keyOf(obj: Any, m: ClassMapping): List<Term> = when {
        !m.isEntity -> objectTerms(obj, m)
        else -> m.fields.flatMap { f ->
            when {
                f is FieldMapping.Basic && f.isId -> listOf(f.property.get(obj)?.let { f.codec.encode(it) } ?: NULL_TERM)
                f is FieldMapping.Embedded && f.isId -> objectTerms(f.property.get(obj), f.mapping)
                f is FieldMapping.Reference && f.isId ->
                    f.property.get(obj)?.let { keyOf(it, mapper.mapping(f.target)) } ?: List(f.keySize) { NULL_TERM }
                else -> emptyList()
            }
        }
    }

    /** Writes a referenced entity to its own predicate, plus its association facts (once per object). */
    context(_: Raise<KaspError>)
    private fun cascade(obj: Any, m: ClassMapping) {
        if (!m.isEntity || !written.add(obj)) return
        identity.putIfAbsent(m.kClass to keyOf(obj, m), obj)
        facts += Atom(m.predicate, objectTerms(obj, m))
        writeAssociations(obj, m)
    }

    context(_: Raise<KaspError>)

    private fun writeAssociations(obj: Any, m: ClassMapping) {
        if (m.associations.isEmpty() || !associationsWritten.add(obj)) return
        val key = keyOf(obj, m)
        for (f in m.fields) {
            if (f !is FieldMapping.Association) continue
            val a = f.association
            when (val v = f.property.get(obj)) {
                null -> Unit
                is Map<*, *> -> for ([k, x] in v) facts += Atom(a.predicate, buildList {
                    addAll(key)
                    addAll(encode(a.key!!, k))
                    addAll(encode(a.element, x))
                })
                is Iterable<*> -> for (x in v) facts += Atom(a.predicate, key + encode(a.element, x))
                else -> raise(KaspError.MappingError(m.typeName, "association '${f.name}' is not a collection"))
            }
        }
    }
}

/**
 * Creates objects from the facts of an answer set (JASP's `createObject`). References to
 * entities resolve to input objects when possible (by key), otherwise to objects built from
 * the entity's own facts in the answer set.
 */
internal class ObjectReader(
    private val mapper: Mapper,
    atoms: Collection<Atom>,
    private val identity: Map<EntityKey, Any>,
) {
    private val byPredicate: Map<String, List<Atom>> = atoms.groupBy { it.predicate }
    private val built = HashMap<EntityKey, Any>()
    private val building = HashSet<EntityKey>()
    private val counters = HashMap<KClass<*>, Long>()

    context(_: Raise<KaspError>)

    fun read(predicate: String, type: KType): List<Any?> {
        val cls = type.classifier as? KClass<*> ?: raise(KaspError.MappingError(type.toString(), "unsupported type"))
        val basic = mapper.codecFor(cls)
        val mapping = if (basic == null) mapper.mapping(cls) else null
        val arity = mapping?.arity ?: 1
        val facts = byPredicate[predicate].orEmpty()
        val matching = facts.filter { it.args.size == arity }
        if (matching.isEmpty() && facts.isNotEmpty()) {
            raise(KaspError.ArityMismatch(predicate, arity, facts.first().args.size, "answer set read as ${cls.simpleName}"))
        }
        return matching.map { fact ->
            if (basic != null) decodeBasic(basic, type.isMarkedNullable, fact.args[0], cls) else construct(mapping!!, fact.args, 0)
        }
    }

    context(_: Raise<KaspError>)

    private fun decodeBasic(codec: TermCodec<Any>, nullable: Boolean, term: Term, cls: KClass<*>): Any? {
        if (term == NULL_TERM && nullable) return null
        return codec.decode(term).getOrElse { raise(KaspError.ConversionError(term.toString(), cls.simpleName ?: "?", "incompatible term")) }
    }

    context(_: Raise<KaspError>)

    private fun decode(shape: ValueShape, args: List<Term>, offset: Int): Any? = when (shape) {
        is ValueShape.Basic -> decodeBasic(shape.codec, shape.nullable, args[offset], shape.kClass)
        is ValueShape.Embedded -> construct(shape.mapping, args, offset)
        is ValueShape.Entity -> resolve(shape.kClass, args.subList(offset, offset + shape.size))
    }

    context(_: Raise<KaspError>)

    private fun construct(m: ClassMapping, args: List<Term>, offset: Int): Any {
        val key = m.keyColumns.map { args[offset + it] }
        val cacheable = m.isEntity && GENERATED_VALUE !in key
        if (cacheable) built[m.kClass to key]?.let { return it }

        val values = HashMap<KParameter, Any?>()
        for (f in m.fields) when (f) {
            is FieldMapping.Basic -> {
                val t = args[offset + f.column]
                values[f.parameter] = if (t == GENERATED_VALUE && f.isId) {
                    generate(m.kClass, f.parameter.type.classifier as KClass<*>)
                } else {
                    decodeBasic(f.codec, f.nullable, t, f.parameter.type.classifier as KClass<*>)
                }
            }
            is FieldMapping.Embedded -> {
                val slice = args.subList(offset + f.offset, offset + f.offset + f.mapping.arity)
                values[f.parameter] = if (f.nullable && slice.all { it == NULL_TERM }) null else construct(f.mapping, args, offset + f.offset)
            }
            is FieldMapping.Reference -> {
                val ref = args.subList(offset + f.offset, offset + f.offset + f.keySize)
                values[f.parameter] = if (f.nullable && ref.all { it == NULL_TERM }) null else resolve(f.target, ref)
            }
            is FieldMapping.Association -> values[f.parameter] = associated(f.association, key)
            is FieldMapping.Transient -> if (!f.parameter.isOptional) {
                raise(KaspError.MappingError(m.typeName, "transient property '${f.name}' needs a default value"))
            }
        }
        val obj = try {
            m.constructor.callBy(values)
        } catch (e: Exception) {
            val cause = (e as? java.lang.reflect.InvocationTargetException)?.targetException ?: e
            raise(KaspError.MappingError(m.typeName, "constructor failed: ${cause.message}"))
        }
        if (cacheable) built[m.kClass to key] = obj
        return obj
    }

    context(_: Raise<KaspError>)

    private fun associated(a: AssociationMapping, ownerKey: List<Term>): Any {
        val facts = byPredicate[a.predicate].orEmpty().filter { f ->
            f.args.size == a.columns.size && f.args.subList(0, a.ownerKeySize) == ownerKey
        }
        return when (a.kind) {
            CollectionKind.MAP -> facts.associate { f ->
                decode(a.key!!, f.args, a.ownerKeySize) to decode(a.element, f.args, a.ownerKeySize + a.key.size)
            }
            CollectionKind.SET -> facts.map { decode(a.element, it.args, a.ownerKeySize) }.toSet()
            CollectionKind.LIST, CollectionKind.COLLECTION -> facts.map { decode(a.element, it.args, a.ownerKeySize) }
        }
    }

    context(_: Raise<KaspError>)

    private fun resolve(target: KClass<*>, key: List<Term>): Any {
        val k = target to key
        identity[k]?.let { return it }
        built[k]?.let { return it }
        val tm = mapper.mapping(target)
        val fact = byPredicate[tm.predicate].orEmpty().firstOrNull { f ->
            f.args.size == tm.arity && tm.keyColumns.map { f.args[it] } == key
        } ?: raise(
            KaspError.ConversionError(
                key.joinToString(",", "(", ")"),
                target.simpleName ?: "?",
                "no ${target.simpleName} with this key among the inputs or in predicate '${tm.predicate}'",
            ),
        )
        if (!building.add(k)) raise(KaspError.MappingError(tm.typeName, "cyclic references cannot be rebuilt from facts"))
        try {
            return construct(tm, fact.args, 0)
        } finally {
            building.remove(k)
        }
    }

    /** A fresh identifier: one more than the largest id of the inputs or of those generated so far. */
    context(_: Raise<KaspError>)
    private fun generate(owner: KClass<*>, type: KClass<*>): Any {
        if (type == String::class) return UUID.randomUUID().toString()
        val start = counters.getOrPut(owner) {
            identity.keys.filter { it.first == owner }.mapNotNull { (it.second.singleOrNull() as? Term.Num)?.value }.maxOrNull() ?: 0L
        }
        val max = when (type) {
            Int::class -> Int.MAX_VALUE.toLong()
            Short::class -> Short.MAX_VALUE.toLong()
            Byte::class -> Byte.MAX_VALUE.toLong()
            else -> Long.MAX_VALUE
        }
        // Wrapping around would reuse an identifier the inputs may already have.
        if (start >= max) {
            raise(KaspError.MappingError(owner.simpleName ?: "?", "no ${type.simpleName} identifier is left above $start to generate"))
        }
        val next = start + 1
        counters[owner] = next
        return when (type) {
            Int::class -> next.toInt()
            Short::class -> next.toShort()
            Byte::class -> next.toByte()
            else -> next
        }
    }
}
