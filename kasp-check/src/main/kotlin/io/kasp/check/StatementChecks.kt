package io.kasp.check

import arrow.core.raise.either
import io.kasp.KaspError
import io.kasp.KaspInternalApi
import io.kasp.TextCheck
import io.kasp.syntax.AggregateLiteral
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Choice
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Comparison
import io.kasp.syntax.Literal
import io.kasp.syntax.Rule
import io.kasp.syntax.ShowDirective
import io.kasp.syntax.Statement
import io.kasp.syntax.Term
import io.kasp.syntax.WeakConstraint
import io.kasp.syntax.parseProgram

/** The kinds of findings; each is a diagnostic of its own name, which `@Suppress` takes. */
internal enum class Kind(val diagnostic: String, val warning: Boolean = false) {
    SYNTAX("KASP_SYNTAX"),
    UNSAFE_RULE("KASP_UNSAFE_RULE"),
    GROUNDING("KASP_GROUNDING"),
    NAVIGATION("KASP_NAVIGATION"),
    ARITY("KASP_ARITY"),
    COLUMN("KASP_COLUMN"),
    SCHEMA("KASP_SCHEMA"),
    MAPPING("KASP_MAPPING"),
    INCOMPLETE("KASP_INCOMPLETE", warning = true),

    /** kasp-check itself failed on a text (a bug, or a compiler it does not fit). */
    FAILED("KASP_CHECK_FAILED", warning = true),
}

/** What the plug-in made of a navigation atom in a statement (its text); for a test. */
internal typealias NavigationObserver = (statement: String, result: Navigation.Result) -> Unit

/** A finding at the source offsets [start] (inclusive) to [end] (exclusive). */
internal data class Finding(val kind: Kind, val message: String, val start: Int, val end: Int)

/**
 * The checks of stage 1: each statement of a module text on its own, reporting only what kasp certainly
 * rejects when the module is solved, whatever else the module holds. A statement is checked if the compiler
 * knows all of its text and no text it does not know comes before it. The texts of a module are joined with
 * line breaks, and each is taken to hold whole statements (the contract of [io.kasp.AspModule.rules]).
 */
@OptIn(KaspInternalApi::class)
internal object StatementChecks {
    /**
     * The findings for [text]. Its statements are checked only if [boundsKnown]: not if another text that the
     * module may hold ends inside a statement, a string or a comment. This text may continue it, and then
     * where its statements start and end is unknown; only [Kind.INCOMPLETE] is reported.
     */
    fun check(text: AspText, boundsKnown: Boolean = true, schemas: Schemas = Schemas.None, observer: NavigationObserver? = null): List<Finding> {
        val assembled = text.assemble()
        val split = TextCheck.statements(assembled.text)
        val findings = ArrayList<Finding>()
        for ((index, range) in split.ranges.withIndex()) {
            val uncertain = !boundsKnown || index == 0 && continuesExternal(assembled.text, range)
            if (uncertain || assembled.unknownNear(range)) continue
            findings += statement(assembled, range, schemas, observer)
        }
        when (val rest = split.rest) {
            is TextCheck.Rest.Error -> {
                val range = rest.start..rest.offset
                val first = split.ranges.isEmpty()
                val uncertain = !boundsKnown || first && continuesExternal(assembled.text, range)
                if (!uncertain && !assembled.unknownNear(range)) {
                    findings += syntax(assembled, rest.offset, rest.detail)
                }
            }
            is TextCheck.Rest.Open, TextCheck.Rest.None -> Unit
        }
        openEnd(text)?.let { findings += Finding(Kind.INCOMPLETE, INCOMPLETE, it.first, it.last + 1) }
        return findings
    }

    /**
     * Whether [text] ends inside a statement, a string or a block comment: then the next text of the module
     * may continue it.
     */
    fun endsInsideStatement(text: AspText): Boolean = openEnd(text) != null

    /**
     * The source range of the unfinished statement, string or comment at the end of [text], or null.
     *
     * After a hole that is not numeric, the end counts as unfinished only if that cannot depend on the hole's
     * value, taken to open or close no string, comment or bracket: the known text after the hole, read alone,
     * ends inside a statement and holds no '"', '%', '[' or ']' (which a value could pair with), and the
     * whole text, with each such hole as a space, ends inside a statement with its last token in that rest,
     * so that a hole inside an ASP string or comment (`person("$name").`, `% about $who`) is read as being
     * there, and the rest is code, not part of a comment that known text before the hole began. A hole that is not
     * [neutral][Piece.Hole.neutral] makes the end unknown. Not seen: a text that
     * ends with such a hole, and a value that opens or closes a string, comment or bracket.
     */
    private fun openEnd(text: AspText): IntRange? {
        val last = text.pieces.indexOfLast { it is Piece.Hole && !it.numeric }
        val tail = (if (last < 0) text else AspText(text.pieces.drop(last + 1))).assemble()
        val rest = TextCheck.statements(tail.text).rest as? TextCheck.Rest.Open ?: return null
        if (last >= 0) {
            if (tail.text.any { it in PAIRED } || text.pieces.any { it is Piece.Hole && !it.neutral }) return null
            val whole = text.withHolesAsSpaces()
            val read = TextCheck.statements(whole)
            if (read.rest !is TextCheck.Rest.Open || (read.lastToken ?: -1) < whole.length - tail.text.length) return null
        }
        return tail.source(rest.start until tail.text.length)
    }

    const val PAIRED = "\"%[]"

    /**
     * Whether a text the compiler does not know is in [range] or right after it. The lexer looks one character
     * ahead, so what follows a range can change how it reads: `#` before `show`, `.` before `.3`, `!` before `=`.
     */
    private fun Assembled.unknownNear(range: IntRange): Boolean {
        val next = range.last + 1
        return if (next >= text.length) truncated || hasHole(range) else hasHole(range.first..next)
    }

    private fun statement(assembled: Assembled, range: IntRange, schemas: Schemas, observer: NavigationObserver?): List<Finding> {
        val source = assembled.source(range)
        val text = assembled.text.substring(range)
        val program = either { parseProgram(text) }.fold({ e ->
            val error = e as? KaspError.ParseError ?: return emptyList()
            return listOf(syntax(assembled, minOf(range.first + offsetIn(text, error.line, error.column), range.last), error.detail))
        }, { it })
        val mayBind = program.statements.any { it.constantMayBind() }
        return mapping(assembled, range, program.statements, schemas, observer) + TextCheck.compileErrors(program.statements).mapNotNull { e ->
            val kind = when (e) {
                is KaspError.MappingError -> Kind.NAVIGATION
                is KaspError.UnsafeRule -> if (mayBind) return@mapNotNull null else Kind.UNSAFE_RULE
                is KaspError.GroundingError -> Kind.GROUNDING
                else -> return@mapNotNull null
            }
            Finding(kind, "ASP: ${e.message}", source.first, source.last + 1)
        }.distinct()
    }

    /**
     * The checks against the module's schemas (stage 2): the arity of positional atoms, the columns of named
     * notation, the columns a head atom must give, and named notation on a predicate without a schema. [schemas]
     * holds only what is certain when the module is solved, so each finding is an error kasp raises then.
     */
    private fun mapping(assembled: Assembled, range: IntRange, statements: List<Statement>, schemas: Schemas, observer: NavigationObserver?): List<Finding> {
        if (schemas === Schemas.None) return emptyList()
        val text = assembled.text.substring(range)
        val sites by lazy { TextCheck.sites(text) }
        fun at(offset: Int?, length: Int): Finding.() -> Finding = {
            val from = range.first + (offset ?: 0)
            val source = assembled.source(from..minOf(from + maxOf(length, 1) - 1, range.last))
            copy(start = source.first, end = source.last + 1)
        }
        val findings = ArrayList<Finding>()
        fun report(kind: Kind, error: KaspError, offset: Int?, length: Int) {
            findings += Finding(kind, "ASP: ${error.message}", 0, 0).let(at(offset, length))
        }
        for (st in statements) {
            for ((atom, head) in TextCheck.atoms(st)) {
                if (atom.isNavigation) {
                    // In a head it is an error whatever the schemas are, which compileErrors reports.
                    if (head) continue
                    val path = atom.path!!
                    val result = Navigation.check(path, atom.args.size, atom.toString(), schemas.root(path.first()), schemas::mapping)
                    observer?.invoke(text, result)
                    if (result is Navigation.Result.Error) {
                        val (offset, length) = navigationSite(text, path, result.step)
                        report(Kind.NAVIGATION, result.error, offset, length)
                    }
                    continue
                }
                val p = atom.predicate
                val names = atom.names
                if (names == null) {
                    val arity = schemas.arity(p) ?: continue
                    if (atom.args.size != arity) {
                        val site = sites.firstOrNull { it.predicate == p && it.columns.isEmpty() && atom.args.size in it.arities }
                            ?: sites.firstOrNull { it.predicate == p }
                        report(Kind.ARITY, KaspError.ArityMismatch(p, arity, atom.args.size, st.toString()), site?.offset, p.length)
                    }
                    continue
                }
                val site = sites.firstOrNull { it.predicate == p && it.columns.isNotEmpty() && it.columns.map { c -> c.first }.containsAll(names) }
                    ?: sites.firstOrNull { it.predicate == p && it.columns.isNotEmpty() }
                if (schemas.noSchema(p)) {
                    report(Kind.SCHEMA, KaspError.UnknownSchema(p), site?.offset, p.length)
                    continue
                }
                val schema = schemas.winner(p) ?: continue
                val unknown = names.filter { it !in schema.columns }.distinct()
                for (name in unknown) {
                    val column = site?.columns?.firstOrNull { it.first == name }
                    report(Kind.COLUMN, KaspError.UnknownColumn(p, name, schema.columns), column?.second ?: site?.offset, name.length)
                }
                if (unknown.isEmpty() && head) {
                    val missing = schema.columns.indices.firstOrNull { it !in schema.generated && schema.columns[it] !in names }
                    if (missing != null) {
                        report(Kind.COLUMN, KaspError.MappingError(p, "column '${schema.columns[missing]}' must be given in the head atom $atom"), site?.offset, p.length)
                    }
                }
            }
        }
        return findings.distinct()
    }

    /**
     * Where in [text], a statement, the navigation [path] has its step [step] (the root for 0, the whole path for -1),
     * as an offset and a length; the start of the statement if it cannot be found (a comment in the path).
     */
    private fun navigationSite(text: String, path: List<String>, step: Int): Pair<Int?, Int> {
        val match = Regex("""\[\s*""" + path.joinToString("""\s*\.\s*""") { "(${Regex.escape(it)})" } + """\s*]""").find(text)
            ?: return null to 1
        return when (step) {
            -1 -> match.range.first to match.value.length
            else -> match.groups[step + 1]!!.range.first to path[step].length
        }
    }

    private fun syntax(assembled: Assembled, offset: Int, detail: String): Finding {
        val at = offset.coerceIn(0, assembled.text.length - 1)
        val source = assembled.source(at..at)
        return Finding(Kind.SYNTAX, "ASP syntax error: $detail", source.first, source.last + 1)
    }

    /** The offset in [text] of a 1-based line and column of kasp's lexer, which counts lines by '\n'. */
    private fun offsetIn(text: String, line: Int, column: Int): Int {
        var start = 0
        repeat(line - 1) { start = text.indexOf('\n', start) + 1 }
        return start + column - 1
    }

    /**
     * Whether the first statement of a text starts with what can be the value of an `#external` declaration
     * at the end of the text before it (`[true]`): then it belongs to that declaration.
     */
    private fun continuesExternal(text: String, range: IntRange): Boolean =
        VALUE.containsMatchIn(text.substring(range.first, minOf(range.last + 1, text.length)))

    private val VALUE = Regex("""^\[[^.\]]*]""")

    /**
     * Whether a constant (`#const`, `AspModule.constant`, `SolveOptions.constants`) occurs where it could bind
     * a variable. Its value may be a term with variables (kasp accepts `#const n = X.`), and then the statement
     * may be safe in the module although it is not alone: `p(X) :- q(n).` Such places are positive atoms,
     * equalities, and the conditions of aggregate and choice elements.
     */
    private fun Statement.constantMayBind(): Boolean = when (this) {
        is Rule -> body.any { it.mayBind() } || (head as? Choice)?.elements?.any { e -> e.condition.any { it.mayBind() } } == true
        is WeakConstraint -> body.any { it.mayBind() }
        is ShowDirective -> false
    }

    private fun Literal.mayBind(): Boolean = when (this) {
        is AtomLiteral -> !negated && atom.args.any { it.hasSymbol() }
        is Comparison -> op == CmpOp.EQ && (left.hasSymbol() || right.hasSymbol())
        is AggregateLiteral -> listOfNotNull(aggregate.lower, aggregate.upper).any { it.op == CmpOp.EQ && it.term.hasSymbol() } ||
            aggregate.elements.any { e -> e.condition.any { it.mayBind() } }
    }

    private fun Term.hasSymbol(): Boolean = when (this) {
        is Term.Sym -> true
        is Term.Fn -> args.any { it.hasSymbol() }
        is Term.BinOp -> left.hasSymbol() || right.hasSymbol()
        is Term.Minus -> arg.hasSymbol()
        is Term.Abs -> arg.hasSymbol()
        is Term.Interval -> from.hasSymbol() || to.hasSymbol()
        else -> false
    }

    private const val INCOMPLETE =
        "ASP text ends inside a statement, string or comment, which is not checked: kasp joins the texts of a module " +
            "with line breaks, and each text should hold whole statements"
}
