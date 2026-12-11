package io.kasp.syntax

// ---------------------------------------------------------------------------------------------
// Variables
// ---------------------------------------------------------------------------------------------

/** All variables occurring in the term. */
public fun Term.variables(): Set<String> = mutableSetOf<String>().also { collectVariables(it) }

internal fun Term.collectVariables(out: MutableSet<String>) {
    when (this) {
        is Term.Var -> out += name
        is Term.Fn -> args.forEach { it.collectVariables(out) }
        is Term.BinOp -> {
            left.collectVariables(out); right.collectVariables(out)
        }
        is Term.Minus -> arg.collectVariables(out)
        is Term.Interval -> {
            from.collectVariables(out); to.collectVariables(out)
        }
        else -> Unit
    }
}

/**
 * Variables that matching against a ground term can bind: those not nested inside arithmetic
 * or intervals.
 */
internal fun Term.collectBindable(out: MutableSet<String>) {
    when (this) {
        is Term.Var -> out += name
        is Term.Fn -> args.forEach { it.collectBindable(out) }
        else -> Unit
    }
}

internal fun Atom.variables(): Set<String> = mutableSetOf<String>().also { s -> args.forEach { it.collectVariables(s) } }

/** All variables of a literal, including the local variables of aggregates. */
internal fun Literal.variables(): Set<String> = when (this) {
    is AtomLiteral -> atom.variables()
    is Comparison -> left.variables() + right.variables()
    is AggregateLiteral -> aggregate.variables()
}

internal fun Aggregate.variables(): Set<String> = buildSet {
    lower?.term?.collectVariables(this)
    upper?.term?.collectVariables(this)
    elements.forEach { e ->
        e.terms.forEach { it.collectVariables(this) }
        e.condition.forEach { addAll(it.variables()) }
    }
}

/** Variables of the guards only (these are always global). */
internal fun Aggregate.guardVariables(): Set<String> = buildSet {
    lower?.term?.collectVariables(this)
    upper?.term?.collectVariables(this)
}

internal fun Head.variables(): Set<String> = when (this) {
    is Disjunction -> atoms.flatMapTo(mutableSetOf()) { it.variables() }
    is Choice -> buildSet {
        lower?.term?.collectVariables(this)
        upper?.term?.collectVariables(this)
        elements.forEach { e ->
            addAll(e.atom.variables())
            e.condition.forEach { addAll(it.variables()) }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Generic term mapping over the AST
// ---------------------------------------------------------------------------------------------

/** Applies [f] bottom-up to every sub-term. */
internal fun Term.transform(f: (Term) -> Term): Term = f(
    when (this) {
        is Term.Fn -> Term.Fn(name, args.map { it.transform(f) })
        is Term.BinOp -> Term.BinOp(op, left.transform(f), right.transform(f))
        is Term.Minus -> Term.Minus(arg.transform(f))
        is Term.Interval -> Term.Interval(from.transform(f), to.transform(f))
        else -> this
    },
)

internal fun Atom.mapTerms(f: (Term) -> Term): Atom = copy(args = args.map { it.transform(f) })

internal fun Literal.mapTerms(f: (Term) -> Term): Literal = when (this) {
    is AtomLiteral -> copy(atom = atom.mapTerms(f))
    is Comparison -> Comparison(left.transform(f), op, right.transform(f))
    is AggregateLiteral -> copy(aggregate = aggregate.mapTerms(f))
}

internal fun Guard.mapTerms(f: (Term) -> Term): Guard = copy(term = term.transform(f))

internal fun Aggregate.mapTerms(f: (Term) -> Term): Aggregate = copy(
    elements = elements.map { e -> AggregateElement(e.terms.map { it.transform(f) }, e.condition.map { it.mapTerms(f) }) },
    lower = lower?.mapTerms(f),
    upper = upper?.mapTerms(f),
)

internal fun Head.mapTerms(f: (Term) -> Term): Head = when (this) {
    is Disjunction -> Disjunction(atoms.map { it.mapTerms(f) })
    is Choice -> Choice(
        elements.map { ChoiceElement(it.atom.mapTerms(f), it.condition.map { l -> l.mapTerms(f) }) },
        lower?.mapTerms(f),
        upper?.mapTerms(f),
    )
}

internal fun Statement.mapTerms(f: (Term) -> Term): Statement = when (this) {
    is Rule -> Rule(head?.mapTerms(f), body.map { it.mapTerms(f) })
    is WeakConstraint -> WeakConstraint(body.map { it.mapTerms(f) }, weight.transform(f), level.transform(f), terms.map { it.transform(f) })
    is ShowDirective -> this
}

/** Applies [f] to every atom (heads, bodies, aggregate and choice conditions). */
internal fun Literal.mapAtoms(f: (Atom) -> Atom): Literal = when (this) {
    is AtomLiteral -> copy(atom = f(atom))
    is Comparison -> this
    is AggregateLiteral -> copy(
        aggregate = aggregate.copy(
            elements = aggregate.elements.map { e -> e.copy(condition = e.condition.map { it.mapAtoms(f) }) },
        ),
    )
}

internal fun Statement.mapAtoms(f: (Atom) -> Atom): Statement = when (this) {
    is Rule -> Rule(
        when (val h = head) {
            null -> null
            is Disjunction -> Disjunction(h.atoms.map(f))
            is Choice -> h.copy(elements = h.elements.map { e -> ChoiceElement(f(e.atom), e.condition.map { it.mapAtoms(f) }) })
        },
        body.map { it.mapAtoms(f) },
    )
    is WeakConstraint -> copy(body = body.map { it.mapAtoms(f) })
    is ShowDirective -> this
}

/** Every atom occurring in the statement, with the position it occurs in. */
internal fun Statement.atoms(): Sequence<Pair<Atom, AtomPosition>> = sequence {
    fun lits(ls: List<Literal>): Sequence<Pair<Atom, AtomPosition>> = sequence {
        for (l in ls) when (l) {
            is AtomLiteral -> yield(l.atom to if (l.negated) AtomPosition.NEGATIVE else AtomPosition.POSITIVE)
            is Comparison -> Unit
            is AggregateLiteral -> for (e in l.aggregate.elements) yieldAll(lits(e.condition))
        }
    }
    when (this@atoms) {
        is Rule -> {
            when (val h = head) {
                is Disjunction -> h.atoms.forEach { yield(it to AtomPosition.HEAD) }
                is Choice -> h.elements.forEach { e ->
                    yield(e.atom to AtomPosition.HEAD)
                    yieldAll(lits(e.condition))
                }
                null -> Unit
            }
            yieldAll(lits(body))
        }
        is WeakConstraint -> yieldAll(lits(body))
        is ShowDirective -> Unit
    }
}

internal enum class AtomPosition { HEAD, POSITIVE, NEGATIVE }

// ---------------------------------------------------------------------------------------------
// Evaluation of (ground-after-substitution) terms
// ---------------------------------------------------------------------------------------------

/**
 * Substitutes [binding] and evaluates arithmetic. Returns `null` when the term is undefined:
 * an unbound variable, arithmetic on non-integers, division by zero, or an interval.
 */
internal fun Term.evaluate(binding: Map<String, Term>): Term? = when (this) {
    is Term.Num, is Term.Sym, is Term.Str, Term.Inf, Term.Sup -> this
    is Term.Var -> binding[name]
    is Term.Fn -> {
        val out = ArrayList<Term>(args.size)
        var ok = true
        for (a in args) {
            val v = a.evaluate(binding)
            if (v == null) {
                ok = false; break
            }
            out += v
        }
        if (ok) Term.Fn(name, out) else null
    }
    is Term.BinOp -> {
        val l = left.evaluate(binding) as? Term.Num
        val r = right.evaluate(binding) as? Term.Num
        if (l == null || r == null) null else op.apply(l.value, r.value)?.let(Term::Num)
    }
    is Term.Minus -> when (val v = arg.evaluate(binding)) {
        is Term.Num -> Term.Num(-v.value)
        else -> null
    }
    is Term.Interval -> null
}

/** True if the term contains an interval somewhere. */
internal fun Term.hasInterval(): Boolean = when (this) {
    is Term.Interval -> true
    is Term.Fn -> args.any { it.hasInterval() }
    is Term.BinOp -> left.hasInterval() || right.hasInterval()
    is Term.Minus -> arg.hasInterval()
    else -> false
}

/** Expands intervals (as a cartesian product) and evaluates; undefined combinations are dropped. */
internal fun Term.expand(binding: Map<String, Term>): List<Term> {
    if (!hasInterval()) return listOfNotNull(evaluate(binding))
    return when (this) {
        is Term.Interval -> {
            val a = from.evaluate(binding) as? Term.Num
            val b = to.evaluate(binding) as? Term.Num
            if (a == null || b == null) emptyList() else (a.value..b.value).map(Term::Num)
        }
        is Term.Fn -> cartesian(args.map { it.expand(binding) }).map { Term.Fn(name, it) }
        is Term.BinOp -> {
            val ls = left.expand(binding)
            val rs = right.expand(binding)
            ls.flatMap { l -> rs.mapNotNull { r -> Term.BinOp(op, l, r).evaluate(binding) } }
        }
        is Term.Minus -> arg.expand(binding).mapNotNull { Term.Minus(it).evaluate(binding) }
        else -> listOfNotNull(evaluate(binding))
    }
}

internal fun <T> cartesian(lists: List<List<T>>): List<List<T>> =
    lists.fold(listOf(emptyList())) { acc, xs -> acc.flatMap { prefix -> xs.map { prefix + it } } }
