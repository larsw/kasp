package io.kasp

import arrow.core.NonEmptyList
import arrow.core.nonEmptyListOf

/**
 * Every failure kasp can report. Operations that can fail take a `Raise<KaspError>` context
 * parameter: call them inside `either { }` for an `Either<KaspError, T>`, or inside [kasp] to
 * get a [KaspException] instead.
 */
public sealed interface KaspError {
    public val message: String

    /** Syntax error in ASP text, with a 1-based source position. */
    public data class ParseError(val line: Int, val column: Int, val detail: String) : KaspError {
        override val message: String get() = "parse error at $line:$column: $detail"
    }

    /**
     * A rule contains variables that nothing binds: a positive literal (outside arithmetic, but a
     * sum or difference with constants is solved for its variable), an equality `X = t` whose other
     * side is bound, or an aggregate `X = #agg{...}` whose elements do not contain X. The message
     * says so if one of the variables occurs in arithmetic, or in the elements of an aggregate
     * compared with it by `=`, where what binds it may not be obvious (not part of equality).
     */
    public data class UnsafeRule(val rule: String, val variables: Set<String>) : KaspError {
        private var explained: Boolean = false

        internal constructor(rule: String, variables: Set<String>, explained: Boolean) : this(rule, variables) {
            this.explained = explained
        }

        internal fun renamed(variables: Set<String>): UnsafeRule = UnsafeRule(rule, variables, explained)

        override val message: String
            get() = "unsafe variable(s) ${variables.sorted().joinToString()} in rule: $rule" + if (explained) " ($BINDING)" else ""

        private companion object {
            const val BINDING = "a variable is bound by a positive literal, by an equality X = t whose other side is bound " +
                "(X+c and X-c are solved for X), or by X = #agg{...} if X does not occur in its elements"
        }
    }

    /** A predicate is used with an arity different from the one prescribed by its mapping. */
    public data class ArityMismatch(val predicate: String, val expected: Int, val actual: Int, val context: String) :
        KaspError {
        override val message: String
            get() = "predicate '$predicate' is mapped with arity $expected but used with arity $actual in: $context"
    }

    /** Named (non-positional) notation refers to a column the predicate schema does not have. */
    public data class UnknownColumn(val predicate: String, val column: String, val known: List<String>) : KaspError {
        override val message: String
            get() = "predicate '$predicate' has no column '$column' (columns: ${known.joinToString()})"
    }

    /** Named notation or navigation used on a predicate whose schema is unknown. */
    public data class UnknownSchema(val predicate: String) : KaspError {
        override val message: String get() = "no schema is known for predicate '$predicate'"
    }

    /** A Kotlin type cannot be mapped to (or from) ASP facts. */
    public data class MappingError(val type: String, val detail: String) : KaspError {
        override val message: String get() = "cannot map $type: $detail"
    }

    /** A term in an answer set cannot be converted back to the expected Kotlin type. */
    public data class ConversionError(val term: String, val target: String, val detail: String) : KaspError {
        override val message: String get() = "cannot convert term $term to $target: $detail"
    }

    /** The program is well-formed but cannot be grounded (e.g. recursion through a non-convex aggregate). */
    public data class GroundingError(val detail: String) : KaspError {
        override val message: String get() = "grounding error: $detail"
    }

    /** A database operation failed: JDBC, or SPARQL with kasp-rdf. */
    public data class DatabaseError(val detail: String, val cause: Throwable? = null) : KaspError {
        override val message: String get() = "database error: $detail"
    }

    /** Several independent validation errors, reported together. */
    public data class Many(val errors: NonEmptyList<KaspError>) : KaspError {
        override val message: String get() = errors.joinToString(separator = "\n") { it.message }
    }
}

/**
 * Combines two errors into one [KaspError.Many], keeping their order and flattening nested ones:
 * the `combine` function for accumulating errors with Arrow's `mapOrAccumulate`.
 */
internal operator fun KaspError.plus(other: KaspError): KaspError = KaspError.Many(causes() + other.causes())

private fun KaspError.causes(): NonEmptyList<KaspError> = if (this is KaspError.Many) errors else nonEmptyListOf(this)

/** Exception wrapper for callers that prefer exceptions over typed errors; see [kasp]. */
public class KaspException(public val error: KaspError) : RuntimeException(error.message)
