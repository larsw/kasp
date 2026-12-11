package io.kasp

import arrow.core.NonEmptyList

/**
 * Every failure kasp can report. Public APIs return `Either<KaspError, T>`; internally the
 * library is written against Arrow's `Raise<KaspError>` DSL.
 */
public sealed interface KaspError {
    public val message: String

    /** Syntax error in ASP text, with a 1-based source position. */
    public data class ParseError(val line: Int, val column: Int, val detail: String) : KaspError {
        override val message: String get() = "parse error at $line:$column: $detail"
    }

    /** A rule contains variables that are not bound by a positive body literal. */
    public data class UnsafeRule(val rule: String, val variables: Set<String>) : KaspError {
        override val message: String
            get() = "unsafe variable(s) ${variables.sorted().joinToString()} in rule: $rule"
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

    /** The program is well-formed but cannot be grounded (e.g. recursion through aggregates). */
    public data class GroundingError(val detail: String) : KaspError {
        override val message: String get() = "grounding error: $detail"
    }

    /** A JDBC operation failed. */
    public data class DatabaseError(val detail: String, val cause: Throwable? = null) : KaspError {
        override val message: String get() = "database error: $detail"
    }

    /** Several independent validation errors, reported together. */
    public data class Many(val errors: NonEmptyList<KaspError>) : KaspError {
        override val message: String get() = errors.joinToString(separator = "\n") { it.message }
    }
}

/** Exception wrapper for callers that prefer exceptions over `Either`. */
public class KaspException(public val error: KaspError) : RuntimeException(error.message)
