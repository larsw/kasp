package io.kasp.syntax

// Pools `p(1;2)` are expanded ("unpooled") by the parser, as gringo does: they never reach the AST
// that parseProgram returns. While parsing, a pool is held in a function term with a reserved name
// that no ASP text can produce (identifiers cannot start with '#').

/** Function name of a pooled term: its arguments are the alternatives, `(1;2)` or `f(1;2)`. */
internal const val POOL: String = "#pool"

/**
 * Function name of the single argument of a pooled atom `p(1,2;3)`: its arguments are tuples
 * holding the argument vectors, `(1,2)` and `(3)`.
 */
internal const val ARGUMENT_POOL: String = "#args"

/**
 * The statements a statement with pools stands for, following gringo (clingo 5):
 *  - a pool in a term stands for each of its alternatives: `f(1;2)` for `f(1)` and `f(2)`;
 *  - a rule stands for one rule per combination of the alternatives of its head atoms and body
 *    literals, so `p(1;2).` is two facts, `a :- q(1;2).` two rules (a disjunction of bodies), and
 *    `a :- not q(1;2).` the rules `a :- not q(1).` and `a :- not q(2).`;
 *  - inside a choice or aggregate element (atom, tuple or condition), the element stands for one
 *    element per combination, all in the same choice or aggregate.
 */
internal fun Statement.unpool(): List<Statement> = when (this) {
    is Rule -> {
        val heads = head?.unpool() ?: listOf(null)
        val bodies = body.unpoolConjunction()
        heads.flatMap { h -> bodies.map { b -> Rule(h, b) } }
    }
    is WeakConstraint -> body.unpoolConjunction().flatMap { b ->
        weight.unpool().flatMap { w ->
            level.unpool().flatMap { l -> cartesian(terms.map { it.unpool() }).map { ts -> WeakConstraint(b, w, l, ts) } }
        }
    }
    is ShowDirective -> listOf(this)
}

/** The alternatives of a term with pools; a term without pools is its only alternative. */
internal fun Term.unpool(): List<Term> = when (this) {
    is Term.Fn -> if (name == POOL) args.flatMap { it.unpool() } else cartesian(args.map { it.unpool() }).map { Term.Fn(name, it) }
    is Term.BinOp -> left.unpool().flatMap { l -> right.unpool().map { r -> Term.BinOp(op, l, r) } }
    is Term.Minus -> arg.unpool().map(Term::Minus)
    is Term.Abs -> arg.unpool().map(Term::Abs)
    is Term.Interval -> from.unpool().flatMap { f -> to.unpool().map { t -> Term.Interval(f, t) } }
    is Term.Num, is Term.Sym, is Term.Str, Term.Inf, Term.Sup, is Term.Var -> listOf(this)
}

internal fun Atom.unpool(): List<Atom> {
    val pooled = args.singleOrNull()
    val vectors = if (pooled is Term.Fn && pooled.name == ARGUMENT_POOL) pooled.args.map { (it as Term.Fn).args } else listOf(args)
    return vectors.flatMap { v -> cartesian(v.map { it.unpool() }).map { copy(args = it) } }
}

private fun Guard?.unpool(): List<Guard?> = this?.let { g -> g.term.unpool().map { Guard(g.op, it) } } ?: listOf(null)

private fun Head.unpool(): List<Head> = when (this) {
    is Disjunction -> cartesian(atoms.map { it.unpool() }).map(::Disjunction)
    is Choice -> {
        val unpooled = elements.flatMap { e ->
            e.atom.unpool().flatMap { a -> e.condition.unpoolConjunction().map { c -> ChoiceElement(a, c) } }
        }
        lower.unpool().flatMap { l -> upper.unpool().map { u -> Choice(unpooled, l, u) } }
    }
}

/** The alternatives of a conjunction: one per combination of the alternatives of its literals. */
private fun List<Literal>.unpoolConjunction(): List<List<Literal>> = cartesian(map { it.unpool() })

private fun Literal.unpool(): List<Literal> = when (this) {
    is AtomLiteral -> atom.unpool().map { AtomLiteral(it, negated) }
    is Comparison -> left.unpool().flatMap { l -> right.unpool().map { r -> Comparison(l, op, r) } }
    is AggregateLiteral -> {
        val elements = aggregate.elements.flatMap { e ->
            cartesian(e.terms.map { it.unpool() }).flatMap { ts -> e.condition.unpoolConjunction().map { c -> AggregateElement(ts, c) } }
        }
        aggregate.lower.unpool().flatMap { l ->
            aggregate.upper.unpool().map { u -> AggregateLiteral(aggregate.copy(elements = elements, lower = l, upper = u), negated) }
        }
    }
}
