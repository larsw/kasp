package io.kasp.mapping

import arrow.core.Option
import arrow.core.getOrElse
import arrow.core.toOption
import io.kasp.syntax.Term
import java.math.BigDecimal
import java.math.BigInteger
import java.net.URI
import java.time.Instant
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.LocalTime
import java.util.UUID
import kotlin.reflect.KClass

/** Converts values of a basic type to a single ASP term and back. */
public interface TermCodec<T : Any> {
    public fun encode(value: T): Term

    /** The value that [term] denotes, or [arrow.core.None] if it does not denote a value of this type. */
    public fun decode(term: Term): Option<T>
}

/** Symbol used for `null` values. */
public val NULL_TERM: Term = Term.Sym("null")

/** Placeholder for identifiers generated when objects are created from facts. */
public val GENERATED_VALUE: Term = Term.Sym("generatedvalue")

/** The built-in codecs are written with nullable decoders; `null` becomes [arrow.core.None]. */
private inline fun <T : Any> codec(crossinline enc: (T) -> Term, crossinline dec: (Term) -> T?): TermCodec<T> =
    object : TermCodec<T> {
        override fun encode(value: T): Term = enc(value)
        override fun decode(term: Term): Option<T> = dec(term).toOption()
    }

private fun textOf(term: Term): String? = when (term) {
    is Term.Str -> term.value
    is Term.Sym -> term.name
    is Term.Num -> term.value.toString()
    else -> null
}

private fun longOf(term: Term): Long? = when (term) {
    is Term.Num -> term.value
    is Term.Str -> term.value.toLongOrNull()
    else -> null
}

/** Text-based codec for types with a canonical `toString` / `parse` pair (always quoted). */
private inline fun <T : Any> textual(crossinline parse: (String) -> T): TermCodec<T> =
    codec({ Term.Str(it.toString()) }, { t -> textOf(t)?.let { runCatching { parse(it) }.getOrNull() } })

internal object BuiltinCodecs {
    val all: Map<KClass<*>, TermCodec<*>> = mapOf(
        // JASP's rule: toString(), kept as-is when it is a symbolic constant or integer, quoted otherwise.
        String::class to codec({ Term.fromText(it) }, ::textOf),
        Int::class to codec({ Term.Num(it.toLong()) }, { t -> longOf(t)?.takeIf { it in Int.MIN_VALUE..Int.MAX_VALUE }?.toInt() }),
        Long::class to codec({ Term.Num(it) }, ::longOf),
        Short::class to codec({ Term.Num(it.toLong()) }, { t -> longOf(t)?.takeIf { it in Short.MIN_VALUE..Short.MAX_VALUE }?.toShort() }),
        Byte::class to codec({ Term.Num(it.toLong()) }, { t -> longOf(t)?.takeIf { it in Byte.MIN_VALUE..Byte.MAX_VALUE }?.toByte() }),
        Boolean::class to codec(
            { if (it) Term.TRUE else Term.FALSE },
            { t ->
                when (textOf(t)) {
                    "true" -> true
                    "false" -> false
                    else -> null
                }
            },
        ),
        Char::class to codec({ Term.fromText(it.toString()) }, { t -> textOf(t)?.singleOrNull() }),
        BigInteger::class to codec(
            { v -> if (v.bitLength() < 64) Term.Num(v.toLong()) else Term.Str(v.toString()) },
            { t -> textOf(t)?.toBigIntegerOrNull() },
        ),
        Double::class to codec({ Term.Str(it.toString()) }, { t -> textOf(t)?.toDoubleOrNull() }),
        Float::class to codec({ Term.Str(it.toString()) }, { t -> textOf(t)?.toFloatOrNull() }),
        BigDecimal::class to textual(::BigDecimal),
        LocalDate::class to textual(LocalDate::parse),
        LocalDateTime::class to textual(LocalDateTime::parse),
        LocalTime::class to textual(LocalTime::parse),
        Instant::class to textual(Instant::parse),
        UUID::class to textual(UUID::fromString),
        // IRIs: iri("http://..."); a plain string is accepted as well when reading.
        URI::class to codec(
            { Term.iri(it.toString()) },
            { t -> Term.iriOf(t).getOrElse { (t as? Term.Str)?.value }?.let { runCatching { URI(it) }.getOrNull() } },
        ),
        // Raw terms map to themselves.
        Term::class to codec({ it }, { it }),
        Term.Num::class to codec({ it }, { it as? Term.Num }),
        Term.Sym::class to codec({ it }, { it as? Term.Sym }),
        Term.Str::class to codec({ it }, { it as? Term.Str }),
    )

    /** Enum constants become lower-case symbols (`RED` -> `red`), quoted if not a valid symbol. */
    fun <E : Enum<E>> enumCodec(type: Class<E>): TermCodec<E> {
        val constants = type.enumConstants
        return codec(
            { e -> e.name.lowercase().let { if (Term.isSymbol(it)) Term.Sym(it) else Term.Str(e.name) } },
            { t ->
                val text = textOf(t)
                constants.firstOrNull { it.name == text } ?: constants.firstOrNull { it.name.lowercase() == text }
            },
        )
    }
}
