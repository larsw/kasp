package io.kasp.syntax

import arrow.core.Option
import arrow.core.toOption

/**
 * ASP terms. Ground terms are [Num], [Sym], [Str], [Fn], [Inf] and [Sup]; the remaining
 * cases only occur in non-ground programs and disappear during grounding.
 *
 * `toString()` renders every term in ASP-Core syntax.
 */
public sealed interface Term {

    /** Integer constant. */
    public data class Num(val value: Long) : Term {
        // Long.hashCode is the identity on small values, which makes List.hashCode of integer
        // tuples collide heavily (961 + 31x + y); mix the bits (murmur3 fmix64) instead.
        override fun hashCode(): Int {
            var h = value
            h = (h xor (h ushr 33)) * -0xae502812aa7333L
            h = (h xor (h ushr 33)) * -0x3b314601e57a13adL
            h = h xor (h ushr 33)
            return h.toInt()
        }

        override fun toString(): String = value.toString()
    }

    /** Symbolic constant, e.g. `red`. */
    public data class Sym(val name: String) : Term {
        override fun toString(): String = name
    }

    /** Quoted string constant, e.g. `"Rome"`. */
    public data class Str(val value: String) : Term {
        override fun toString(): String = quote(value)
    }

    /** Function term `f(t1,...,tn)`; an empty [name] denotes a tuple `(t1,...,tn)`. */
    public data class Fn(val name: String, val args: List<Term>) : Term {
        override fun toString(): String {
            val inner = args.joinToString(",")
            return when {
                name.isNotEmpty() -> "$name($inner)"
                args.size == 1 -> "($inner,)"
                else -> "($inner)"
            }
        }
    }

    /** `#inf`, smaller than every other term. */
    public data object Inf : Term {
        override fun toString(): String = "#inf"
    }

    /** `#sup`, greater than every other term. */
    public data object Sup : Term {
        override fun toString(): String = "#sup"
    }

    /** Variable. Names starting with `_` are anonymous (each `_` gets a fresh name when parsed). */
    public data class Var(val name: String) : Term {
        val isAnonymous: Boolean get() = name.startsWith("_")
        override fun toString(): String = if (isAnonymous) "_" else name
    }

    /** Binary arithmetic. */
    public data class BinOp(val op: ArithOp, val left: Term, val right: Term) : Term {
        override fun toString(): String = "(${left}${op.symbol}${right})"
    }

    /** Unary minus. */
    public data class Minus(val arg: Term) : Term {
        override fun toString(): String = "-($arg)"
    }

    /** Absolute value `|arg|` of an integer expression. */
    public data class Abs(val arg: Term) : Term {
        override fun toString(): String = "|$arg|"
    }

    /** Interval `from..to`, expanded to all integers in between during grounding. */
    public data class Interval(val from: Term, val to: Term) : Term {
        override fun toString(): String = "$from..$to"
    }

    public companion object {
        public val TRUE: Term = Sym("true")
        public val FALSE: Term = Sym("false")

        public fun of(value: Long): Term = Num(value)
        public fun of(value: Int): Term = Num(value.toLong())

        /** Name of the function term that represents an IRI: `iri("http://example.org/a")`. */
        public const val IRI: String = "iri"

        /** The term for an IRI, `iri("...")`, as used for `java.net.URI` values and RDF data. */
        public fun iri(value: String): Fn = Fn(IRI, listOf(Str(value)))

        /** The IRI that [term] denotes if it has the form `iri("...")`, otherwise [arrow.core.None]. */
        public fun iriOf(term: Term): Option<String> =
            ((term as? Fn)?.takeIf { it.name == IRI }?.args?.singleOrNull() as? Str)?.value.toOption()

        /** Renders [value] as an ASP string literal (with escapes). */
        public fun quote(value: String): String = buildString {
            append('"')
            for (c in value) when (c) {
                '"' -> append("\\\"")
                '\\' -> append("\\\\")
                '\n' -> append("\\n")
                '\t' -> append("\\t")
                else -> append(c)
            }
            append('"')
        }

        private val IDENTIFIER = Regex("[a-z][A-Za-z0-9_]*")
        private val INTEGER = Regex("0|-?[1-9][0-9]*")

        /** True if [text] is a valid symbolic constant (and not a reserved word). */
        public fun isSymbol(text: String): Boolean = IDENTIFIER.matches(text) && text != "not"

        /**
         * JASP's default rendering of a basic value: the `toString()` form, used as-is when it is a
         * symbolic constant or a (canonical) integer, quoted otherwise.
         */
        public fun fromText(text: String): Term = when {
            isSymbol(text) -> Sym(text)
            INTEGER.matches(text) -> text.toLongOrNull()?.let(::Num) ?: Str(text)
            else -> Str(text)
        }
    }
}

public enum class ArithOp(public val symbol: String) {
    PLUS("+"), MINUS("-"), TIMES("*"), DIV("/"), MOD("\\"), POW("**");

    /**
     * Applies the operator; `null` means the result is undefined (e.g. division by zero).
     * Nullable rather than `Option`: this runs in the grounder's inner loop.
     */
    internal fun apply(a: Long, b: Long): Long? = when (this) {
        PLUS -> a + b
        MINUS -> a - b
        TIMES -> a * b
        DIV -> if (b == 0L) null else a / b
        MOD -> if (b == 0L) null else a % b
        POW -> if (b < 0) null else {
            // Exponentiation by squaring: same (wrapping) result as b repeated multiplications.
            var r = 1L
            var base = a
            var e = b
            while (e > 0) {
                if (e and 1L == 1L) r *= base
                base *= base
                e = e shr 1
            }
            r
        }
    }
}

/** True if the term contains no variables, arithmetic or intervals. */
public val Term.isGround: Boolean
    get() = when (this) {
        is Term.Num, is Term.Sym, is Term.Str, Term.Inf, Term.Sup -> true
        is Term.Fn -> args.all { it.isGround }
        is Term.Var, is Term.BinOp, is Term.Minus, is Term.Abs, is Term.Interval -> false
    }

/**
 * Total order on ground terms, as in ASP-Core-2 and clingo:
 * `#inf < integers < constants < strings < function terms and tuples < #sup`. Constants compare by
 * name and strings by content (by code points), functions by arity, then name, then arguments.
 */
public object TermOrder : Comparator<Term> {
    private fun rank(t: Term): Int = when (t) {
        Term.Inf -> 0
        is Term.Num -> 1
        is Term.Sym -> 2
        is Term.Fn -> if (t.args.isEmpty()) 2 else 4 // the empty tuple is a constant without a name
        is Term.Str -> 3
        Term.Sup -> 5
        else -> 6
    }

    override fun compare(a: Term, b: Term): Int {
        val ra = rank(a)
        val rb = rank(b)
        if (ra != rb) return ra.compareTo(rb)
        return when (a) {
            is Term.Num -> a.value.compareTo((b as Term.Num).value)
            is Term.Str -> compareText(a.value, (b as Term.Str).value)
            is Term.Sym, is Term.Fn -> compareFunctions(a, b)
            else -> a.toString().compareTo(b.toString())
        }
    }

    /** By code points: `String.compareTo` puts supplementary characters (surrogate pairs) before U+E000 to U+FFFF. */
    private fun compareText(a: String, b: String): Int {
        for (i in 0 until minOf(a.length, b.length)) {
            val x = a[i]
            val y = b[i]
            if (x != y) return if (x.isSurrogate() != y.isSurrogate()) x.isSurrogate().compareTo(y.isSurrogate()) else x.compareTo(y)
        }
        return a.length.compareTo(b.length)
    }

    private fun compareFunctions(a: Term, b: Term): Int {
        val na = if (a is Term.Fn) a.name else (a as Term.Sym).name
        val aa = if (a is Term.Fn) a.args else emptyList()
        val nb = if (b is Term.Fn) b.name else (b as Term.Sym).name
        val ab = if (b is Term.Fn) b.args else emptyList()
        if (aa.size != ab.size) return aa.size.compareTo(ab.size)
        val byName = na.compareTo(nb)
        if (byName != 0) return byName
        for (i in aa.indices) {
            val c = compare(aa[i], ab[i])
            if (c != 0) return c
        }
        return 0
    }
}
