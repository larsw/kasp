package io.kasp

import arrow.core.raise.either
import io.kasp.ground.CoreRewriter
import io.kasp.ground.Grounder
import io.kasp.module.withoutSchemas
import io.kasp.syntax.Lexer
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomPosition
import io.kasp.syntax.Program
import io.kasp.syntax.Statement
import io.kasp.syntax.Tok
import io.kasp.syntax.Token
import io.kasp.syntax.atoms
import kotlin.reflect.KType

/**
 * What `kasp-check`, the compile-time check of ASP text, needs of the core: where the statements of a text
 * are, as kasp's lexer and parser divide it, and the errors kasp raises for statements of a module before it
 * grounds them. Nothing else should use it.
 */
@KaspInternalApi
public object TextCheck {
    /**
     * The statements of a text: [ranges] of character offsets, what comes after the last one, and the offset
     * of the last token the lexer read ([lastToken], null if none).
     */
    public class Statements(public val ranges: List<IntRange>, public val rest: Rest, public val lastToken: Int? = null)

    /** The text after the last whole statement. */
    public sealed interface Rest {
        /** Nothing but white space and comments. */
        public data object None : Rest

        /** A statement that does not end, or a string or block comment that does not end, from [start]. */
        public data class Open(val start: Int) : Rest

        /** A character that kasp's lexer rejects at [offset], in the statement that starts at [start]. */
        public data class Error(val start: Int, val offset: Int, val detail: String) : Rest
    }

    /**
     * Divides [text] into statements without parsing them: a statement ends with a '.' that is not in a
     * navigation path (in square brackets) or a column name of named notation (`address.city:`), and the
     * weight of a weak constraint or the value of an `#external` declaration after its '.' belong to it, as
     * the parser reads them. A statement that the parser rejects is found all the same, so that its error is
     * the parser's. Where it is not clear whether a '.' ends a statement, two statements may come as one
     * range, which still parses as they do in the whole text. Lexing stops at the first character the lexer
     * rejects.
     */
    public fun statements(text: String): Statements {
        var lexer: Lexer? = null
        val error = either { Lexer(text, this).also { lexer = it }.tokenize() }.leftOrNull() as KaspError.ParseError?
        val tokens = lexer!!.tokens.filter { it.type != Tok.EOF }
        val lineStarts = text.indices.filter { text[it] == '\n' }.map { it + 1 }.let { listOf(0) + it }
        fun offset(line: Int, column: Int) = lineStarts[line - 1] + column - 1
        fun start(t: Token) = offset(t.line, t.col)
        fun at(i: Int, type: Tok) = i in tokens.indices && tokens[i].type == type

        /** Whether the '.' at [i] is in a column name of named notation, `a.b.c:`. */
        fun inColumn(i: Int): Boolean {
            if (!at(i - 1, Tok.IDENT)) return false
            var j = i
            while (at(j, Tok.DOT) && at(j + 1, Tok.IDENT)) j += 2
            return j > i && at(j, Tok.COLON)
        }

        val ranges = ArrayList<IntRange>()
        var first = 0
        var depth = 0
        var i = 0
        while (i < tokens.size) {
            when (tokens[i].type) {
                Tok.LBRACK -> depth++
                Tok.RBRACK -> depth = maxOf(0, depth - 1)
                Tok.DOT -> if (depth == 0 && !inColumn(i)) {
                    var last = i
                    // The value of an `#external` at the end of the text before may come first: `[true] :~ p.`
                    val value = at(first, Tok.LBRACK) && at(first + 1, Tok.IDENT) && at(first + 2, Tok.RBRACK) && first + 3 < i
                    val opening = tokens[if (value) first + 3 else first]
                    if (opening.type == Tok.WIF && at(i + 1, Tok.LBRACK)) {
                        last = (i + 1 until tokens.size).firstOrNull { at(it, Tok.RBRACK) } ?: break
                    } else if (opening.type == Tok.WIF && i + 1 == tokens.size) {
                        break // the weight may follow in the next text
                    } else if (opening.type == Tok.DIRECTIVE && opening.text == "#external" &&
                        at(i + 1, Tok.LBRACK) && at(i + 2, Tok.IDENT) && at(i + 3, Tok.RBRACK)
                    ) {
                        last = i + 3
                    }
                    ranges += start(tokens[first])..start(tokens[last])
                    first = last + 1
                    i = last
                }
                else -> Unit
            }
            i++
        }
        val from = if (first < tokens.size) start(tokens[first]) else null
        val rest = when {
            error != null && error.detail.startsWith("unterminated") -> Rest.Open(from ?: offset(error.line, error.column))
            error != null -> offset(error.line, error.column).let { Rest.Error(from ?: it, it, error.detail) }
            from != null -> Rest.Open(from)
            else -> Rest.None
        }
        return Statements(ranges, rest, tokens.lastOrNull()?.let { start(it) })
    }

    /**
     * The atoms of [statement] that the schema rewriting of a module reads, each with whether it is in the head
     * (where named notation must give the columns that are not generated): those whose arities are checked
     * against the schemas, in the order the check reads them.
     */
    public fun atoms(statement: Statement): List<Pair<Atom, Boolean>> = statement.atoms().map { (atom, position) -> atom to (position == AtomPosition.HEAD) }.toList()

    /**
     * Where a predicate name may stand in [text] as the name of an atom: at [offset], the [predicate] (with a '-'
     * right before it, classical negation, also as `-p`), the number of arguments of each of its argument vectors
     * (one, or several for a pool `p(1,2;3)`, none for `p`), and the column names of named notation in its
     * parentheses with their offsets. Function terms look the same and come too; the lexer stops at the first
     * character it rejects.
     */
    public class Site(public val predicate: String, public val offset: Int, public val arities: Set<Int>, public val columns: List<Pair<String, Int>>)

    public fun sites(text: String): List<Site> {
        var lexer: Lexer? = null
        either { Lexer(text, this).also { lexer = it }.tokenize() }
        val tokens = lexer!!.tokens.filter { it.type != Tok.EOF }
        val lineStarts = text.indices.filter { text[it] == '\n' }.map { it + 1 }.let { listOf(0) + it }
        fun start(t: Token) = lineStarts[t.line - 1] + t.col - 1
        val sites = ArrayList<Site>()
        for ((i, t) in tokens.withIndex()) {
            if (t.type != Tok.IDENT) continue
            val arities = LinkedHashSet<Int>()
            val columns = ArrayList<Pair<String, Int>>()
            if (i + 1 < tokens.size && tokens[i + 1].type == Tok.LPAREN) {
                var depth = 0
                var arguments = 1
                var j = i + 1
                var argumentStart = true
                while (j < tokens.size) {
                    val type = tokens[j].type
                    when {
                        type == Tok.LPAREN || type == Tok.LBRACK || type == Tok.LBRACE -> depth++
                        type == Tok.RPAREN || type == Tok.RBRACK || type == Tok.RBRACE -> depth--
                    }
                    if (depth == 0) break
                    if (depth == 1 && type == Tok.COMMA) arguments++
                    if (depth == 1 && type == Tok.SEMI) { arities += arguments; arguments = 1 }
                    if (depth == 1 && argumentStart && type == Tok.IDENT) {
                        var k = j
                        while (k + 2 < tokens.size && tokens[k + 1].type == Tok.DOT && tokens[k + 2].type == Tok.IDENT) k += 2
                        if (k + 1 < tokens.size && tokens[k + 1].type == Tok.COLON) {
                            columns += (j..k step 2).joinToString(".") { tokens[it].text } to start(tokens[j])
                        }
                    }
                    argumentStart = depth == 1 && (type == Tok.COMMA || type == Tok.SEMI) || depth == 1 && j == i + 1
                    j++
                }
                val empty = j == i + 2
                arities += if (empty) 0 else arguments
            } else {
                arities += 0
            }
            sites += Site(t.text, start(t), arities, columns)
            if (i > 0 && tokens[i - 1].type == Tok.MINUS) sites += Site("-${t.text}", start(tokens[i - 1]), arities, columns)
        }
        return sites
    }

    /**
     * The schemas that a module with these inputs and outputs (each a predicate with the type that `input` or
     * `output` passes on, such as `typeOf<Iterable<T>>()`) collects when it is solved, by predicate: the columns
     * and the key columns that a rule head may leave out. For the test that compares kasp-check's own mapping
     * with kasp's.
     */
    context(_: arrow.core.raise.Raise<KaspError>)
    public fun schemas(inputs: List<Pair<String, KType>>, outputs: List<Pair<String, KType>>): Map<String, Pair<List<String>, Set<Int>>> {
        val module = AspModule()
        inputs.forEach { (predicate, type) -> module.addInput(predicate, null, type, null) }
        outputs.forEach { (predicate, type) -> module.output(Relation<Any>(predicate, type)) }
        return module.collectSchemas().first.mapValues { (_, schema) -> schema.columns to schema.generatedColumns }
    }

    /**
     * The error that rewriting [text] raises in a module with these inputs (a predicate, the type that `input` passes
     * on and an alias) and outputs (named notation, navigation and arities against the schemas the module collects),
     * or null if there is none. For the test that compares kasp-check's navigation with kasp's.
     */
    public fun rewriteError(inputs: List<Triple<String, KType, String?>>, outputs: List<Pair<String, KType>>, text: String): KaspError? {
        val module = AspModule().rules(text)
        inputs.forEach { (predicate, type, alias) -> module.addInput(predicate, null, type, alias) }
        outputs.forEach { (predicate, type) -> module.output(Relation<Any>(predicate, type)) }
        return either { module.program() }.leftOrNull()
    }

    /**
     * The errors that solving a module with [statements] raises for them, whatever its schemas and data,
     * once its text parses: a navigation atom in a head, unsafe variables and the grounding errors that one
     * statement decides (an aggregate without comparison). Empty if there are none.
     */
    public fun compileErrors(statements: List<Statement>): List<KaspError> =
        either { Grounder.compile(CoreRewriter.rewrite(Program(statements.map { withoutSchemas(it) }))) }
            .fold({ e -> if (e is KaspError.Many) e.errors else listOf(e) }, { emptyList() })
}
