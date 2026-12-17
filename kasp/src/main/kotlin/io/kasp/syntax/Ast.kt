package io.kasp.syntax

import arrow.core.Option

/** Predicate name and arity, rendered `name/arity`. */
public data class Signature(val name: String, val arity: Int) {
    override fun toString(): String = "$name/$arity"
}

/**
 * An atom `p(t1,...,tn)`.
 *
 * Two surface forms from JASP are represented here as well and removed by rewriting before
 * grounding:
 *  - named (non-positional) notation `person(name: X, height: H)`: [names] holds the column
 *    name of each argument;
 *  - association navigation `[e.skills](E, S)`: [path] holds the navigation path and
 *    [predicate] is empty.
 *
 * Classical negation `-p(X)` is encoded in the predicate name (`"-p"`).
 */
public data class Atom(
    val predicate: String,
    val args: List<Term> = emptyList(),
    val names: List<String>? = null,
    val path: List<String>? = null,
) {
    val signature: Signature get() = Signature(predicate, args.size)
    val isNamed: Boolean get() = names != null
    val isNavigation: Boolean get() = path != null

    override fun toString(): String {
        val head = if (path != null) "[${path.joinToString(".")}]" else predicate
        if (args.isEmpty()) return head
        val inner = if (names != null) {
            args.indices.joinToString(",") { "${names[it]}:${args[it]}" }
        } else {
            args.joinToString(",")
        }
        return "$head($inner)"
    }

    public companion object {
        public operator fun invoke(predicate: String, vararg args: Term): Atom = Atom(predicate, args.toList())
    }
}

/** Body literal. */
public sealed interface Literal

/** `p(X)` or `not p(X)`. */
public data class AtomLiteral(val atom: Atom, val negated: Boolean = false) : Literal {
    override fun toString(): String = if (negated) "not $atom" else atom.toString()
}

/** Built-in comparison `t1 op t2`. */
public data class Comparison(val left: Term, val op: CmpOp, val right: Term) : Literal {
    override fun toString(): String = "$left${op.symbol}$right"
}

/** Aggregate literal, possibly default-negated. */
public data class AggregateLiteral(val aggregate: Aggregate, val negated: Boolean = false) : Literal {
    override fun toString(): String = if (negated) "not $aggregate" else aggregate.toString()
}

public enum class CmpOp(public val symbol: String) {
    EQ("="), NE("!="), LT("<"), LE("<="), GT(">"), GE(">=");

    /** Whether `a op b` holds given `compare(a, b)`. */
    public fun holds(comparison: Int): Boolean = when (this) {
        EQ -> comparison == 0
        NE -> comparison != 0
        LT -> comparison < 0
        LE -> comparison <= 0
        GT -> comparison > 0
        GE -> comparison >= 0
    }

    /** The operator obtained by swapping the operands: `a < b` iff `b > a`. */
    public fun flip(): CmpOp = when (this) {
        EQ -> EQ
        NE -> NE
        LT -> GT
        LE -> GE
        GT -> LT
        GE -> LE
    }
}

public enum class AggFunction(public val symbol: String) {
    COUNT("#count"), SUM("#sum"), MIN("#min"), MAX("#max")
}

/** Aggregate bound: a lower guard reads `term op AGG`, an upper guard `AGG op term`. */
public data class Guard(val op: CmpOp, val term: Term)

/** `lower #fn{ elements } upper`. */
public data class Aggregate(
    val function: AggFunction,
    val elements: List<AggregateElement>,
    val lower: Guard? = null,
    val upper: Guard? = null,
) {
    override fun toString(): String = buildString {
        lower?.let { append(it.term).append(it.op.symbol) }
        append(function.symbol).append('{')
        append(elements.joinToString(";"))
        append('}')
        upper?.let { append(it.op.symbol).append(it.term) }
    }
}

/** `t1,...,tn : l1,...,lm`. */
public data class AggregateElement(val terms: List<Term>, val condition: List<Literal> = emptyList()) {
    override fun toString(): String =
        terms.joinToString(",") + if (condition.isEmpty()) "" else ":" + condition.joinToString(",")
}

/** Rule head. A rule with a `null` head is an integrity constraint. */
public sealed interface Head

/** `a1 | ... | an`; a single atom is an ordinary (normal) head. */
public data class Disjunction(val atoms: List<Atom>) : Head {
    override fun toString(): String = atoms.joinToString(" | ")
}

/** `lower { a1 : c1; ...; an : cn } upper`. */
public data class Choice(
    val elements: List<ChoiceElement>,
    val lower: Guard? = null,
    val upper: Guard? = null,
) : Head {
    override fun toString(): String = buildString {
        lower?.let { append(it.term).append(it.op.symbol) }
        append('{').append(elements.joinToString(";")).append('}')
        upper?.let { append(it.op.symbol).append(it.term) }
    }
}

public data class ChoiceElement(val atom: Atom, val condition: List<Literal> = emptyList()) {
    override fun toString(): String =
        atom.toString() + if (condition.isEmpty()) "" else ":" + condition.joinToString(",")
}

/** Top-level program statement. */
public sealed interface Statement

/**
 * Predicate of the body literal that marks the rule an `#external` declaration stands for (see
 * [Rule.isExternal]); its argument is the value as a string. ASP text cannot produce it:
 * identifiers cannot start with '#'.
 */
internal const val EXTERNAL: String = "#external"

/** The values an `#external` declaration may give its atoms. */
internal val EXTERNAL_VALUES: Set<String> = setOf("true", "false", "free", "release")

/** The marker literal of an `#external` declaration giving the value [value] (see [Rule.isExternal]). */
internal fun externalMarker(value: String): AtomLiteral = AtomLiteral(Atom(EXTERNAL, listOf(Term.Str(value))))

/** Whether [literal] is the marker of an `#external` declaration. */
internal fun isExternalMarker(literal: Literal): Boolean = literal is AtomLiteral && literal.atom.predicate == EXTERNAL

/** The value given by the `#external` declaration this rule stands for, if it stands for one. */
internal fun Rule.externalValue(): Option<String> =
    Option.fromNullable(body.firstOrNull(::isExternalMarker)).map { ((it as AtomLiteral).atom.args.single() as Term.Str).value }

/** `head :- body.` */
public data class Rule(val head: Head?, val body: List<Literal> = emptyList()) : Statement {
    val isFact: Boolean get() = body.isEmpty() && head is Disjunction && head.atoms.size == 1

    /**
     * Whether this rule stands for an `#external p : conditions. [value]` declaration: its head is
     * `p`, its body the conditions and a marker literal holding the value. Such a rule does not
     * derive `p`. The conditions only select the instances of `p`, as in clingo: every instance
     * whose conditions are not certainly false is external, whatever their truth in an answer set.
     * An instance gets the value of the first declaration (in program order) that selects it, or
     * `false` if any declaration releases it; but an atom that a ground rule defines (see
     * the README) is not external, and its value is dropped, as with clingo.
     */
    val isExternal: Boolean get() = body.any(::isExternalMarker)

    override fun toString(): String = when {
        isExternal -> {
            val conditions = body.filterNot(::isExternalMarker)
            val atom = (head as? Disjunction)?.atoms?.singleOrNull() ?: error("an external declaration has one atom: $head")
            val value = externalValue().getOrNull()
            "#external $atom${if (conditions.isEmpty()) "" else " : " + conditions.joinToString(", ")}. [$value]"
        }
        head == null -> ":- ${body.joinToString(", ")}."
        body.isEmpty() -> "$head."
        else -> "$head :- ${body.joinToString(", ")}."
    }
}

/** Weak constraint `:~ body. [weight@level, terms]`. */
public data class WeakConstraint(
    val body: List<Literal>,
    val weight: Term,
    val level: Term = Term.Num(0),
    val terms: List<Term> = emptyList(),
) : Statement {
    override fun toString(): String {
        val tail = if (terms.isEmpty()) "" else "," + terms.joinToString(",")
        return ":~ ${body.joinToString(", ")}. [$weight@$level$tail]"
    }
}

/** `#show p/n.` restricts the atoms reported in answer sets; `#show.` (null) hides everything. */
public data class ShowDirective(val signature: Signature?) : Statement {
    override fun toString(): String = if (signature == null) "#show." else "#show $signature."
}

/** A logic program: an ordered list of statements. */
public data class Program(val statements: List<Statement>) {
    public operator fun plus(other: Program): Program = Program(statements + other.statements)

    override fun toString(): String = statements.joinToString("\n")

    public companion object {
        public val EMPTY: Program = Program(emptyList())
    }
}
