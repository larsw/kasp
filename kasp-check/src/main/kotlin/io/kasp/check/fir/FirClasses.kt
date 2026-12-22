package io.kasp.check.fir

import io.kasp.check.AnnotationModel
import io.kasp.check.ClassModel
import io.kasp.check.MappingModel
import io.kasp.check.ParameterModel
import io.kasp.check.TypeModel
import org.jetbrains.kotlin.descriptors.ClassKind
import org.jetbrains.kotlin.descriptors.annotations.AnnotationUseSiteTarget
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.declarations.DirectDeclarationsAccess
import org.jetbrains.kotlin.fir.declarations.FirDeclarationOrigin
import org.jetbrains.kotlin.fir.declarations.FirProperty
import org.jetbrains.kotlin.fir.declarations.FirRegularClass
import org.jetbrains.kotlin.fir.declarations.primaryConstructorIfAny
import org.jetbrains.kotlin.fir.declarations.toAnnotationClassId
import org.jetbrains.kotlin.fir.declarations.utils.correspondingValueParameterFromPrimaryConstructor
import org.jetbrains.kotlin.fir.declarations.utils.isExpect
import org.jetbrains.kotlin.fir.declarations.utils.isInlineOrValue
import org.jetbrains.kotlin.fir.declarations.utils.isInner
import org.jetbrains.kotlin.fir.expressions.FirAnnotation
import org.jetbrains.kotlin.fir.resolve.fullyExpandedType
import org.jetbrains.kotlin.fir.resolve.lookupSuperTypes
import org.jetbrains.kotlin.fir.resolve.toRegularClassSymbol
import org.jetbrains.kotlin.fir.symbols.SymbolInternals
import org.jetbrains.kotlin.fir.symbols.impl.FirPropertySymbol
import org.jetbrains.kotlin.fir.symbols.impl.FirRegularClassSymbol
import org.jetbrains.kotlin.fir.types.ConeClassLikeType
import org.jetbrains.kotlin.fir.types.ConeDefinitelyNotNullType
import org.jetbrains.kotlin.fir.types.ConeFlexibleType
import org.jetbrains.kotlin.fir.types.ConeKotlinType
import org.jetbrains.kotlin.fir.types.ConeKotlinTypeProjection
import org.jetbrains.kotlin.fir.types.ConeStarProjection
import org.jetbrains.kotlin.fir.types.ConeTypeParameterType
import org.jetbrains.kotlin.fir.types.coneType

/**
 * Classes and types as kasp's `Mapper` sees them with kotlin-reflect, read from the compiler's symbols. Only
 * Kotlin classes of this compilation are read member by member; a class from a library, a Java class, a local,
 * inner, value or `expect` class, an object, and a class whose mapping annotations have arguments that are not
 * constants are unknown when their members matter (whether they are basic values or collections does not need
 * their members).
 */
@OptIn(SymbolInternals::class, DirectDeclarationsAccess::class)
internal class FirClasses(private val session: FirSession) {
    private val classes = HashMap<String, ClassModel>()

    /**
     * The model of [type] as `typeOf` gives it at run time. A type parameter is [TypeModel.NotAClass] in a property
     * of a class ([inClass]), where kotlin-reflect sees it too, and unknown elsewhere, where it is a reified type
     * argument whose value the compiler does not know.
     */
    fun type(type: ConeKotlinType, inClass: Boolean, depth: Int = 0): TypeModel {
        if (depth > MAX_DEPTH) return TypeModel.Unknown("a type nested too deep")
        val t = when (val e = type.fullyExpandedType(session)) {
            is ConeFlexibleType -> e.lowerBound
            is ConeDefinitelyNotNullType -> e.original
            else -> e
        }
        return when (t) {
            is ConeClassLikeType -> {
                val symbol = t.lookupTag.toRegularClassSymbol(session) ?: return TypeModel.Unknown("class ${t.lookupTag} not found")
                val arguments = t.typeArguments.map { a ->
                    when (a) {
                        is ConeStarProjection -> null
                        is ConeKotlinTypeProjection -> type(a.type, inClass, depth + 1)
                        else -> TypeModel.Unknown("type argument $a")
                    }
                }
                TypeModel.Class(classModel(symbol), arguments)
            }
            is ConeTypeParameterType -> if (inClass) TypeModel.NotAClass else TypeModel.Unknown("type parameter ${t.lookupTag.name}")
            else -> TypeModel.Unknown("type $t")
        }
    }

    fun classModel(symbol: FirRegularClassSymbol): ClassModel = classes.getOrPut(symbol.classId.asString()) {
        val fir = symbol.fir
        ClassModel(
            id = symbol.classId.asString(),
            simpleName = symbol.classId.shortClassName.asString(),
            isEnum = symbol.classKind == ClassKind.ENUM_CLASS,
            isArray = symbol.classId.asString() in ARRAYS,
            supertypes = {
                lookupSuperTypes(symbol, lookupInterfaces = true, deep = true, useSiteSession = session)
                    .map { it.lookupTag.classId.asString() }.toSet() + symbol.classId.asString()
            },
            members = { members(fir) },
        )
    }

    private fun members(fir: FirRegularClass): ClassModel.Members {
        fun unknown(reason: String) = ClassModel.Members(emptyList(), null, reason)
        val symbol = fir.symbol
        // A built-in interface (List, Set, Map, ...) has no constructor and none of the annotations kasp reads.
        if (fir.origin == FirDeclarationOrigin.BuiltIns && fir.classKind == ClassKind.INTERFACE) return ClassModel.Members(emptyList(), null)
        val reason = when {
            fir.origin != FirDeclarationOrigin.Source -> "not a Kotlin class of this compilation (${fir.origin})"
            symbol.classId.isLocal -> "a local class"
            fir.isInner -> "an inner class"
            fir.isInlineOrValue -> "a value class"
            fir.isExpect -> "an expect class"
            fir.classKind != ClassKind.CLASS && fir.classKind != ClassKind.INTERFACE -> "a ${fir.classKind}"
            else -> null
        }
        if (reason != null) return unknown(reason)
        val superclasses = lookupSuperTypes(symbol, lookupInterfaces = true, deep = true, useSiteSession = session)
            .mapNotNull { it.lookupTag.toRegularClassSymbol(session) }
        superclasses.firstOrNull { it.classKind == ClassKind.CLASS && it.classId.asString() != "kotlin/Any" && it.origin is FirDeclarationOrigin.Java }
            ?.let { return unknown("a subclass of the Java class ${it.classId}") }
        val annotations = annotations(fir.annotations) ?: return unknown("an annotation argument that is not a constant")
        if (fir.classKind == ClassKind.INTERFACE) return ClassModel.Members(annotations, null)
        val ctor = symbol.primaryConstructorIfAny(session) ?: return ClassModel.Members(annotations, null)
        val properties = symbol.declarationSymbols.filterIsInstance<FirPropertySymbol>()
        val parameters = ctor.valueParameterSymbols.map { p ->
            val own = annotations(p.fir.annotations) ?: return unknown("an annotation argument that is not a constant")
            val property = properties.firstOrNull { it.fir.correspondingValueParameterFromPrimaryConstructor == p }
            val propertyAnnotations = if (property != null) {
                annotations(propertyAnnotations(property.fir)) ?: return unknown("an annotation argument that is not a constant")
            } else {
                // A plain parameter: kotlin-reflect looks for a member property of its name, in the class or a supertype.
                val transient = own.any { it.classId == MappingModel.ASP_TRANSIENT || it.classId.endsWith("persistence/Transient") }
                val inherited = superclasses.any { it.classId.asString() != "kotlin/Any" }
                if (!transient && (inherited || properties.any { it.name == p.name })) return unknown("parameter '${p.name}' may match a property declared elsewhere")
                null
            }
            ParameterModel(p.name.asString(), type(p.resolvedReturnType, inClass = true), own, propertyAnnotations)
        }
        return ClassModel.Members(annotations, parameters)
    }

    /** What kotlin-reflect reads for a property: its own annotations, those of its backing field and its getter. */
    private fun propertyAnnotations(property: FirProperty): List<FirAnnotation> =
        property.annotations + property.backingField?.annotations.orEmpty() + property.getter?.annotations.orEmpty()

    /**
     * The mapping annotations among [annotations] that kotlin-reflect sees on a parameter, property, field or getter,
     * with their String arguments; null if an argument of one of them is not a constant the plug-in can read.
     */
    private fun annotations(annotations: List<FirAnnotation>): List<AnnotationModel>? = annotations.mapNotNull { a ->
        if (a.useSiteTarget in HIDDEN) return@mapNotNull null
        val id = a.toAnnotationClassId(session)?.asString() ?: return null
        if (id !in MappingModel.ANNOTATIONS) return@mapNotNull null
        val strings = HashMap<String, String>()
        for ((name, value) in a.argumentMapping.mapping) {
            strings[name.asString()] = constantString(value, session) ?: return null
        }
        AnnotationModel(id, strings)
    }.distinct()

    private companion object {
        const val MAX_DEPTH = 16

        /** Where an annotation is not on the parameter, property, field or getter that kotlin-reflect reads. */
        val HIDDEN = setOf(
            AnnotationUseSiteTarget.FILE, AnnotationUseSiteTarget.RECEIVER, AnnotationUseSiteTarget.PROPERTY_SETTER,
            AnnotationUseSiteTarget.SETTER_PARAMETER, AnnotationUseSiteTarget.PROPERTY_DELEGATE_FIELD,
        )

        val ARRAYS = setOf(
            "kotlin/Array", "kotlin/IntArray", "kotlin/LongArray", "kotlin/ShortArray", "kotlin/ByteArray", "kotlin/CharArray",
            "kotlin/BooleanArray", "kotlin/FloatArray", "kotlin/DoubleArray",
        )
    }
}
