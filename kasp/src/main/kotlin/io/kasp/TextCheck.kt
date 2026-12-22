package io.kasp

import arrow.core.raise.either
import io.kasp.ground.CoreRewriter
import io.kasp.ground.Grounder
import io.kasp.module.withoutSchemas
import io.kasp.syntax.Lexer
import io.kasp.syntax.Program
import io.kasp.syntax.Statement
import io.kasp.syntax.Tok
import io.kasp.syntax.Token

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
     * The errors that solving a module with [statements] raises for them, whatever its schemas and data,
     * once its text parses: a navigation atom in a head, unsafe variables and the grounding errors that one
     * statement decides (an aggregate without comparison). Empty if there are none.
     */
    public fun compileErrors(statements: List<Statement>): List<KaspError> =
        either { Grounder.compile(CoreRewriter.rewrite(Program(statements.map { withoutSchemas(it) }))) }
            .fold({ e -> if (e is KaspError.Many) e.errors else listOf(e) }, { emptyList() })
}
