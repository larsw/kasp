package io.kasp.syntax

import arrow.core.raise.Raise
import io.kasp.KaspError

/**
 * Parses ASP text (ASP-Core-2 plus common DLV/clingo extensions) into a [Program].
 *
 * [constants] override `#const` declarations in the text, like clingo's `-c name=value`.
 * `#include "file".` directives are resolved by [includes]; by default they are an error, since
 * the text does not come from a file.
 */
context(raise: Raise<KaspError>)
public fun parseProgram(
    text: String,
    constants: Map<String, Term> = emptyMap(),
    includes: IncludeResolver = IncludeResolver.NONE,
): Program = parseProgram(listOf(ProgramSource(text)), constants, includes)

/** The signature of 0.3.0, kept for binary compatibility; use the overload with `includes`. */
@Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
context(raise: Raise<KaspError>)
public fun parseProgram(text: String, constants: Map<String, Term> = emptyMap()): Program =
    parseProgram(listOf(ProgramSource(text)), constants, IncludeResolver.NONE)

/**
 * Parses several sources (such as the files given on the command line) into one [Program]: as
 * if they were concatenated, except that `#include` names are resolved relative to the file of
 * the source they occur in. [constants] override `#const` declarations in every source.
 */
context(raise: Raise<KaspError>)
public fun parseProgram(
    sources: List<ProgramSource>,
    constants: Map<String, Term>,
    includes: IncludeResolver,
): Program = ParseUnit(includes).run {
    sources.forEach { read(it) }
    program(constants)
}

/** Parses a single term, e.g. for `-c` constant definitions. */
context(raise: Raise<KaspError>)
public fun parseTerm(text: String): Term = Parser(Lexer(text, raise).tokenize(), raise).singleTerm()

/** A statement read by the parser, or an `#include` directive to be resolved after the source is read. */
internal sealed interface Item {
    data class Read(val statement: Statement) : Item
    data class Include(val name: String, val directive: Token) : Item
}

internal class Parser(private val tokens: List<Token>, private val raise: Raise<KaspError>) {
    private var pos = 0
    private var anonymous = 0

    /** Tokens after which a term starts: a `|` after one of them opens an absolute value. */
    private val termStarts: Set<Tok> = setOf(
        Tok.PLUS, Tok.MINUS, Tok.STAR, Tok.SLASH, Tok.BACKSLASH, Tok.POW, Tok.LPAREN, Tok.COMMA, Tok.BAR,
        Tok.EQ, Tok.NE, Tok.LT, Tok.LE, Tok.GT, Tok.GE, Tok.DOTDOT,
    )

    /** The first pool (`p(1;2)`) read, if any: statements with pools are unpooled after parsing. */
    var firstPool: Token? = null
        private set

    private val peek: Token get() = tokens[pos]
    private fun peekAt(offset: Int): Token = tokens[minOf(pos + offset, tokens.size - 1)]
    private fun at(type: Tok): Boolean = peek.type == type
    private fun atIdent(text: String): Boolean = peek.type == Tok.IDENT && peek.text == text

    private fun fail(msg: String, token: Token = peek): Nothing =
        raise.raise(KaspError.ParseError(token.line, token.col, msg))

    private fun advance(): Token = tokens[pos].also { if (it.type != Tok.EOF) pos++ }

    private fun accept(type: Tok): Boolean = if (at(type)) {
        advance(); true
    } else {
        false
    }

    private fun expect(type: Tok, what: String): Token =
        if (at(type)) advance() else fail("expected $what but found $peek")

    // -----------------------------------------------------------------------------------------
    // Program and statements
    // -----------------------------------------------------------------------------------------

    /**
     * Reads every statement and `#const` declaration (into [constants]) of the source. `#program
     * base.` is accepted and ignored; `#external` declarations become marked rules.
     */
    fun items(constants: MutableMap<String, Term>): List<Item> {
        val items = ArrayList<Item>()
        while (!at(Tok.EOF)) {
            anonymous = 0
            val t = peek
            when {
                t.type == Tok.DIRECTIVE && t.text == "#const" -> {
                    advance()
                    val name = expect(Tok.IDENT, "constant name").text
                    expect(Tok.EQ, "'='")
                    val start = pos
                    val value = term()
                    // As in clingo, a constant has one value: a ';' in it can only make a pool.
                    (start until pos).firstOrNull { tokens[it].type == Tok.SEMI }?.let {
                        fail("a pool (';') is not allowed in a #const value", tokens[it])
                    }
                    expect(Tok.DOT, "'.'")
                    constants[name] = value
                }
                t.type == Tok.DIRECTIVE && t.text == "#include" -> {
                    advance()
                    val name = expect(Tok.STRING, "a file name in quotes after #include").text
                    expect(Tok.DOT, "'.'")
                    items += Item.Include(name, t)
                }
                t.type == Tok.DIRECTIVE && t.text == "#program" -> program()
                t.type == Tok.DIRECTIVE && t.text == "#external" -> external().forEach { items += Item.Read(it) }
                else -> statement().forEach { items += Item.Read(it) }
            }
        }
        return items
    }

    /** `#program base.`: the only program part, so the directive changes nothing. */
    private fun program() {
        advance()
        val name = expect(Tok.IDENT, "a program name")
        if (name.text != "base" || !at(Tok.DOT)) {
            fail("only '#program base.' is supported: kasp grounds a single program part", name)
        }
        advance()
    }

    /**
     * `#external p(X) : body. [value]` declares atoms whose truth value a session can assign (see
     * [io.kasp.AspSession.assign]). Otherwise an external atom keeps the value given in the text, as with
     * the clingo command line: `false` (the default) and `release` make it false, `true` true and `free`
     * a choice; rules may define it all the same. The declaration becomes a rule marked as one (see
     * [Rule.isExternal]); the grounder gives the values.
     */
    private fun external(): List<Statement> {
        advance()
        val atom = atom()
        val body = if (accept(Tok.COLON)) conjunction() else emptyList()
        expect(Tok.DOT, "'.' at the end of the #external declaration")
        // `[` may also start a navigation atom `[e.p](...)` in the next statement.
        val value = if (!at(Tok.LBRACK) || peekAt(1).type != Tok.IDENT || peekAt(2).type != Tok.RBRACK) {
            "false"
        } else {
            advance()
            val value = advance()
            advance()
            if (value.text !in EXTERNAL_VALUES) fail("expected true, false, free or release but found $value", value)
            value.text
        }
        return listOf(Rule(Disjunction(listOf(atom)), body + externalMarker(value)))
    }

    fun singleTerm(): Term = term().also {
        if (!at(Tok.EOF)) fail("unexpected $peek after term")
        firstPool?.let { fail("a pool (';') is not allowed in a single term", it) }
    }

    /** The literals of a rule body that is the whole source; none if the source is empty. */
    fun singleBody(): List<Literal> {
        if (at(Tok.EOF)) return emptyList()
        val literals = body()
        if (!at(Tok.EOF)) fail("expected ',' or the end of the literals but found $peek")
        firstPool?.let { fail("a pool (';') is not allowed here", it) }
        return literals
    }

    private fun statement(): List<Statement> {
        val t = peek
        return when {
            t.type == Tok.DIRECTIVE && t.text == "#show" -> listOf(show())
            t.type == Tok.DIRECTIVE && (t.text == "#minimize" || t.text == "#maximize") -> optimize()
            t.type == Tok.WIF -> listOf(weakConstraint())
            t.type == Tok.IF -> {
                advance()
                val body = body()
                expect(Tok.DOT, "'.' at the end of the constraint")
                listOf(Rule(null, body))
            }
            else -> {
                val head = head()
                val body = if (accept(Tok.IF)) body() else emptyList()
                expect(Tok.DOT, "'.' at the end of the rule")
                listOf(Rule(head, body))
            }
        }
    }

    private fun show(): Statement {
        advance()
        if (accept(Tok.DOT)) return ShowDirective(null)
        val neg = accept(Tok.MINUS)
        val name = expect(Tok.IDENT, "predicate name").text
        expect(Tok.SLASH, "'/'")
        val arity = expect(Tok.NUMBER, "arity").text.toInt()
        expect(Tok.DOT, "'.'")
        return ShowDirective(Signature(if (neg) "-$name" else name, arity))
    }

    private fun weakConstraint(): Statement {
        expect(Tok.WIF, "':~'")
        val body = body()
        expect(Tok.DOT, "'.'")
        expect(Tok.LBRACK, "'[' starting the weight of the weak constraint")
        val weight = term()
        val level = if (accept(Tok.AT) || accept(Tok.COLON)) term() else Term.Num(0)
        val terms = ArrayList<Term>()
        while (accept(Tok.COMMA)) terms += term()
        expect(Tok.RBRACK, "']'")
        return WeakConstraint(body, weight, level, terms)
    }

    /** `#minimize { w@l,t : body; ... }.` desugars to one weak constraint per element. */
    private fun optimize(): List<Statement> {
        val maximize = advance().text == "#maximize"
        expect(Tok.LBRACE, "'{'")
        val result = ArrayList<Statement>()
        if (!at(Tok.RBRACE)) {
            do {
                val weight = term()
                val level = if (accept(Tok.AT)) term() else Term.Num(0)
                val terms = ArrayList<Term>()
                while (accept(Tok.COMMA)) terms += term()
                val cond = if (accept(Tok.COLON)) conjunction() else emptyList()
                val w = if (maximize) negate(weight) else weight
                result += WeakConstraint(cond, w, level, terms)
            } while (accept(Tok.SEMI))
        }
        expect(Tok.RBRACE, "'}'")
        expect(Tok.DOT, "'.'")
        return result
    }

    private fun negate(t: Term): Term = if (t is Term.Num) Term.Num(-t.value) else Term.Minus(t)

    // -----------------------------------------------------------------------------------------
    // Heads
    // -----------------------------------------------------------------------------------------

    private fun head(): Head = if (choiceAhead()) choice() else disjunction()

    /**
     * A head is a choice if a `{` occurs (at nesting depth 0) before the end of the head. A `|`
     * ends a disjunctive head's first atom unless it opens or closes an absolute value, as in the
     * bound of `|X| { a ; b }`: it opens one where a term starts (at the start of the head or after
     * an operator, `(`, `,` or an opening `|`), and closes the innermost open one elsewhere.
     */
    private fun choiceAhead(): Boolean {
        var i = pos
        var depth = 0
        var absolute = 0
        while (true) {
            val t = tokens[i]
            when (t.type) {
                Tok.LPAREN, Tok.LBRACK -> depth++
                Tok.RPAREN, Tok.RBRACK -> depth--
                Tok.LBRACE -> if (depth == 0 && absolute == 0) return true
                Tok.BAR -> when {
                    i == pos || tokens[i - 1].type in termStarts -> absolute++
                    absolute > 0 -> absolute--
                    depth == 0 -> return false
                }
                Tok.IF, Tok.DOT, Tok.EOF, Tok.SEMI -> if (depth == 0 || t.type == Tok.EOF) return false
                Tok.IDENT -> if (depth == 0 && t.text == "v" && i > pos) return false
                else -> Unit
            }
            i++
        }
    }

    private fun disjunction(): Head {
        val atoms = arrayListOf(atom())
        while (at(Tok.BAR) || at(Tok.SEMI) || atIdent("v")) {
            advance()
            atoms += atom()
        }
        if (at(Tok.COLON)) fail("conditional literals in disjunctive heads are not supported")
        return Disjunction(atoms)
    }

    private fun choice(): Head {
        val lower = if (!at(Tok.LBRACE)) {
            val t = term()
            Guard(cmpOp() ?: CmpOp.LE, t)
        } else {
            null
        }
        expect(Tok.LBRACE, "'{'")
        val elements = ArrayList<ChoiceElement>()
        if (!at(Tok.RBRACE)) {
            do {
                val a = atom()
                val cond = if (accept(Tok.COLON)) conjunction() else emptyList()
                elements += ChoiceElement(a, cond)
            } while (accept(Tok.SEMI))
        }
        expect(Tok.RBRACE, "'}'")
        return Choice(elements, lower, upperGuard())
    }

    private fun upperGuard(): Guard? {
        val op = cmpOp()
        if (op != null) return Guard(op, term())
        // `|` after a choice or aggregate can only open an absolute value: `{ a } |X|`.
        return if (at(Tok.NUMBER) || at(Tok.VARIABLE) || at(Tok.BAR)) Guard(CmpOp.LE, term()) else null
    }

    private fun cmpOp(): CmpOp? {
        val op = when (peek.type) {
            Tok.EQ -> CmpOp.EQ
            Tok.NE -> CmpOp.NE
            Tok.LT -> CmpOp.LT
            Tok.LE -> CmpOp.LE
            Tok.GT -> CmpOp.GT
            Tok.GE -> CmpOp.GE
            else -> return null
        }
        advance()
        return op
    }

    // -----------------------------------------------------------------------------------------
    // Bodies and literals
    // -----------------------------------------------------------------------------------------

    private fun body(): List<Literal> {
        val lits = arrayListOf(literal())
        while (at(Tok.COMMA) || at(Tok.SEMI)) {
            advance()
            lits += literal()
        }
        return lits
    }

    /** Comma-separated literals (conditions inside aggregates and choices). */
    private fun conjunction(): List<Literal> {
        val lits = arrayListOf(literal(allowAggregate = false))
        while (accept(Tok.COMMA)) lits += literal(allowAggregate = false)
        return lits
    }

    private fun literal(allowAggregate: Boolean = true): Literal {
        val negated = if (atIdent("not")) {
            advance(); true
        } else {
            false
        }
        if (aggregateAhead()) {
            if (!allowAggregate) fail("nested aggregates are not supported")
            return AggregateLiteral(aggregate(), negated)
        }
        if (at(Tok.LBRACK)) return AtomLiteral(navigationAtom(), negated)

        val atomStart = at(Tok.IDENT) || (at(Tok.MINUS) && peekAt(1).type == Tok.IDENT)
        if (negated) {
            if (!atomStart) fail("expected an atom after 'not'")
            return AtomLiteral(atom(), true)
        }
        if (atomStart) {
            val start = pos
            val a = atom()
            if (!isCmpToken(peek.type)) return AtomLiteral(a)
            // It was the left-hand side of a comparison after all; re-read it as a term.
            pos = start
        }
        val left = term()
        val op = cmpOp() ?: fail("expected a comparison operator but found $peek")
        val right = term()
        return Comparison(left, op, right)
    }

    private fun isCmpToken(t: Tok) = t == Tok.EQ || t == Tok.NE || t == Tok.LT || t == Tok.LE || t == Tok.GT || t == Tok.GE

    private fun isAggregateDirective(t: Token) =
        t.type == Tok.DIRECTIVE && t.text in setOf("#count", "#sum", "#min", "#max")

    /** An aggregate directive occurs before the literal ends (at nesting depth 0). */
    private fun aggregateAhead(): Boolean {
        var i = pos
        var depth = 0
        while (true) {
            val t = tokens[i]
            when {
                isAggregateDirective(t) && depth == 0 -> return true
                t.type == Tok.LPAREN || t.type == Tok.LBRACK -> depth++
                t.type == Tok.RPAREN || t.type == Tok.RBRACK -> depth--
                t.type == Tok.EOF -> return false
                depth <= 0 && t.type in setOf(Tok.COMMA, Tok.SEMI, Tok.DOT, Tok.IF, Tok.COLON, Tok.LBRACE, Tok.RBRACE) ->
                    return false
            }
            i++
        }
    }

    private fun aggregate(): Aggregate {
        val lower = if (!isAggregateDirective(peek)) {
            val t = term()
            Guard(cmpOp() ?: CmpOp.LE, t)
        } else {
            null
        }
        val fn = when (advance().text) {
            "#count" -> AggFunction.COUNT
            "#sum" -> AggFunction.SUM
            "#min" -> AggFunction.MIN
            "#max" -> AggFunction.MAX
            else -> fail("expected an aggregate function")
        }
        expect(Tok.LBRACE, "'{'")
        val elements = ArrayList<AggregateElement>()
        if (!at(Tok.RBRACE)) {
            do {
                val terms = arrayListOf(term())
                while (accept(Tok.COMMA)) terms += term()
                val cond = if (accept(Tok.COLON)) conjunction() else emptyList()
                elements += AggregateElement(terms, cond)
            } while (accept(Tok.SEMI))
        }
        expect(Tok.RBRACE, "'}'")
        return Aggregate(fn, elements, lower, upperGuard())
    }

    // -----------------------------------------------------------------------------------------
    // Atoms
    // -----------------------------------------------------------------------------------------

    private fun atom(): Atom {
        if (at(Tok.LBRACK)) return navigationAtom()
        val neg = accept(Tok.MINUS)
        val nameTok = expect(Tok.IDENT, "a predicate name")
        if (nameTok.text == "not") fail("'not' is not a valid predicate name", nameTok)
        val name = if (neg) "-${nameTok.text}" else nameTok.text
        if (!accept(Tok.LPAREN)) return Atom(name, emptyList())
        if (accept(Tok.RPAREN)) return Atom(name, emptyList())
        if (namedArgumentAhead()) return namedArguments(name)
        val args = arguments()
        if (at(Tok.SEMI)) {
            val vectors = pooledArguments(args)
            expect(Tok.RPAREN, "')'")
            return Atom(name, listOf(Term.Fn(ARGUMENT_POOL, vectors.map { Term.Fn("", it) })))
        }
        expect(Tok.RPAREN, "')'")
        return Atom(name, args)
    }

    /**
     * The argument vectors of a pool such as `p(1,2;3)`, which stands for `p(1,2)` and `p(3)`: [first],
     * and those after each `;`.
     */
    private fun pooledArguments(first: List<Term>): List<List<Term>> {
        if (firstPool == null) firstPool = peek
        val vectors = arrayListOf(first)
        while (accept(Tok.SEMI)) vectors += arguments()
        return vectors
    }

    private fun arguments(): List<Term> {
        val args = arrayListOf(term())
        while (accept(Tok.COMMA)) args += term()
        return args
    }

    /** `name:` or `a.b.c:` at the current position. */
    private fun namedArgumentAhead(): Boolean {
        var i = pos
        if (tokens[i].type != Tok.IDENT) return false
        i++
        while (tokens[i].type == Tok.DOT && tokens[i + 1].type == Tok.IDENT) i += 2
        return tokens[i].type == Tok.COLON
    }

    private fun namedArguments(predicate: String): Atom {
        val names = ArrayList<String>()
        val args = ArrayList<Term>()
        do {
            if (!namedArgumentAhead()) fail("cannot mix named and positional arguments")
            val sb = StringBuilder(advance().text)
            while (accept(Tok.DOT)) sb.append('.').append(expect(Tok.IDENT, "column name").text)
            expect(Tok.COLON, "':'")
            val name = sb.toString()
            if (name in names) fail("column '$name' given twice")
            names += name
            args += term()
        } while (accept(Tok.COMMA))
        expect(Tok.RPAREN, "')'")
        return Atom(predicate, args, names)
    }

    /** `[root.p1.p2](args)` */
    private fun navigationAtom(): Atom {
        expect(Tok.LBRACK, "'['")
        val path = arrayListOf(expect(Tok.IDENT, "a mapped name").text)
        do {
            expect(Tok.DOT, "'.' in navigation path")
            path += expect(Tok.IDENT, "an association name").text
        } while (at(Tok.DOT))
        expect(Tok.RBRACK, "']'")
        val args = ArrayList<Term>()
        if (accept(Tok.LPAREN)) {
            if (!at(Tok.RPAREN)) {
                args += term()
                while (accept(Tok.COMMA)) args += term()
            }
            expect(Tok.RPAREN, "')'")
        }
        return Atom("", args, path = path)
    }

    // -----------------------------------------------------------------------------------------
    // Terms
    // -----------------------------------------------------------------------------------------

    private fun term(): Term {
        val from = additive()
        return if (accept(Tok.DOTDOT)) Term.Interval(from, additive()) else from
    }

    private fun additive(): Term {
        var left = multiplicative()
        while (true) {
            left = when {
                accept(Tok.PLUS) -> Term.BinOp(ArithOp.PLUS, left, multiplicative())
                accept(Tok.MINUS) -> Term.BinOp(ArithOp.MINUS, left, multiplicative())
                else -> return left
            }
        }
    }

    private fun multiplicative(): Term {
        var left = power()
        while (true) {
            left = when {
                accept(Tok.STAR) -> Term.BinOp(ArithOp.TIMES, left, power())
                accept(Tok.SLASH) -> Term.BinOp(ArithOp.DIV, left, power())
                accept(Tok.BACKSLASH) -> Term.BinOp(ArithOp.MOD, left, power())
                else -> return left
            }
        }
    }

    private fun power(): Term {
        val base = unary()
        return if (accept(Tok.POW)) Term.BinOp(ArithOp.POW, base, power()) else base
    }

    private fun unary(): Term {
        if (accept(Tok.MINUS)) {
            if (at(Tok.NUMBER)) {
                // Read "-n" as one literal so that Long.MIN_VALUE, whose magnitude is not a Long, parses.
                val n = advance()
                return Term.Num("-${n.text}".toLongOrNull() ?: fail("integer out of range", n))
            }
            return when (val t = unary()) {
                is Term.Num -> Term.Num(-t.value)
                else -> Term.Minus(t)
            }
        }
        return primary()
    }

    /** Inside parentheses: a single term, or a tuple `t1,...,tn` (`t,` for a one-element tuple). */
    private fun tupleOrTerm(): Term {
        val first = term()
        if (!at(Tok.COMMA)) return first
        val args = arrayListOf(first)
        while (accept(Tok.COMMA)) {
            if (at(Tok.RPAREN) || at(Tok.SEMI)) break
            args += term()
        }
        return Term.Fn("", args)
    }

    private fun primary(): Term {
        val t = peek
        return when (t.type) {
            Tok.NUMBER -> {
                advance()
                Term.Num(t.text.toLongOrNull() ?: fail("integer out of range", t))
            }
            Tok.STRING -> {
                advance(); Term.Str(t.text)
            }
            Tok.VARIABLE -> {
                advance()
                if (t.text == "_") Term.Var("_${++anonymous}") else Term.Var(t.text)
            }
            Tok.IDENT -> {
                // Also keeps `not not #count{...}` from reading as a comparison with a constant `not`.
                if (t.text == "not") fail("'not' is not a valid constant or function name", t)
                advance()
                if (accept(Tok.LPAREN)) {
                    if (accept(Tok.RPAREN)) return Term.Sym(t.text)
                    val args = arguments()
                    if (at(Tok.SEMI)) {
                        val vectors = pooledArguments(args)
                        expect(Tok.RPAREN, "')'")
                        return Term.Fn(POOL, vectors.map { Term.Fn(t.text, it) })
                    }
                    expect(Tok.RPAREN, "')'")
                    Term.Fn(t.text, args)
                } else {
                    Term.Sym(t.text)
                }
            }
            Tok.LPAREN -> {
                advance()
                if (accept(Tok.RPAREN)) return Term.Fn("", emptyList())
                val first = tupleOrTerm()
                if (!at(Tok.SEMI)) {
                    expect(Tok.RPAREN, "')'")
                    return first
                }
                // A pool of terms or tuples: `(1;2)` stands for 1 and 2, `(1,2;3)` for (1,2) and 3.
                if (firstPool == null) firstPool = peek
                val alternatives = arrayListOf(first)
                while (accept(Tok.SEMI)) alternatives += tupleOrTerm()
                expect(Tok.RPAREN, "')'")
                Term.Fn(POOL, alternatives)
            }
            Tok.BAR -> {
                // `|` starts a term only as an absolute value: a disjunction bar follows a complete atom.
                advance()
                val arg = term()
                expect(Tok.BAR, "'|' closing the absolute value")
                Term.Abs(arg)
            }
            Tok.DIRECTIVE -> when (t.text) {
                "#inf", "#infimum" -> {
                    advance(); Term.Inf
                }
                "#sup", "#supremum" -> {
                    advance(); Term.Sup
                }
                else -> fail("unexpected directive ${t.text}")
            }
            else -> fail("expected a term but found $t")
        }
    }
}
