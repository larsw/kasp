package io.kasp.syntax

import arrow.core.raise.Raise
import io.kasp.KaspError

internal enum class Tok {
    IDENT, VARIABLE, NUMBER, STRING, DIRECTIVE,
    LPAREN, RPAREN, LBRACK, RBRACK, LBRACE, RBRACE,
    COMMA, SEMI, DOT, DOTDOT, COLON, IF, WIF, BAR, AT,
    PLUS, MINUS, STAR, POW, SLASH, BACKSLASH,
    EQ, NE, LT, LE, GT, GE,
    EOF,
}

internal data class Token(val type: Tok, val text: String, val line: Int, val col: Int) {
    override fun toString(): String = if (type == Tok.EOF) "end of input" else "'$text'"
}

/** Tokenizer for ASP-Core-2 with DLV extensions (`v` disjunction, `<>`, `[w:l]`). */
internal class Lexer(private val src: String, private val raise: Raise<KaspError>) {
    private var pos = 0
    private var line = 1
    private var col = 1

    /** The tokens read so far: after an error, those before it. */
    val tokens: List<Token> get() = out
    private val out = ArrayList<Token>()

    fun tokenize(): List<Token> {
        while (true) {
            skipTrivia()
            if (pos >= src.length) {
                out += Token(Tok.EOF, "", line, col)
                return out
            }
            out += next()
        }
    }

    private fun fail(msg: String): Nothing = raise.raise(KaspError.ParseError(line, col, msg))

    private fun peek(offset: Int = 0): Char = if (pos + offset < src.length) src[pos + offset] else '\u0000'

    private fun advance(): Char {
        val c = src[pos++]
        if (c == '\n') {
            line++; col = 1
        } else {
            col++
        }
        return c
    }

    private fun skipTrivia() {
        while (pos < src.length) {
            val c = peek()
            when {
                c.isWhitespace() -> advance()
                c == '%' && peek(1) == '*' -> {
                    val startLine = line
                    val startCol = col
                    advance(); advance()
                    while (pos < src.length && !(peek() == '*' && peek(1) == '%')) advance()
                    if (pos >= src.length) raise.raise(KaspError.ParseError(startLine, startCol, "unterminated block comment"))
                    advance(); advance()
                }
                c == '%' -> while (pos < src.length && peek() != '\n') advance()
                else -> return
            }
        }
    }

    private fun next(): Token {
        val startLine = line
        val startCol = col
        fun tok(type: Tok, text: String) = Token(type, text, startLine, startCol)
        fun take(type: Tok, n: Int): Token {
            val text = src.substring(pos, pos + n)
            repeat(n) { advance() }
            return tok(type, text)
        }

        val c = peek()
        return when {
            c.isLetter() || c == '_' -> {
                val start = pos
                while (peek().isLetterOrDigit() || peek() == '_' || peek() == '\'') advance()
                val text = src.substring(start, pos)
                tok(if (c.isUpperCase() || c == '_') Tok.VARIABLE else Tok.IDENT, text)
            }
            c.isDigit() -> {
                val start = pos
                while (peek().isDigit()) advance()
                tok(Tok.NUMBER, src.substring(start, pos))
            }
            c == '"' -> string(startLine, startCol)
            c == '#' -> {
                val start = pos
                advance()
                while (peek().isLetter()) advance()
                val text = src.substring(start, pos)
                if (text.length == 1) fail("expected a directive after '#'")
                tok(Tok.DIRECTIVE, text)
            }
            c == ':' && peek(1) == '-' -> take(Tok.IF, 2)
            c == ':' && peek(1) == '–' -> take(Tok.IF, 2) // ':–' as typeset in papers
            c == ':' && peek(1) == '~' -> take(Tok.WIF, 2)
            c == ':' -> take(Tok.COLON, 1)
            c == '.' && peek(1) == '.' -> take(Tok.DOTDOT, 2)
            c == '.' -> take(Tok.DOT, 1)
            c == '(' -> take(Tok.LPAREN, 1)
            c == ')' -> take(Tok.RPAREN, 1)
            c == '[' -> take(Tok.LBRACK, 1)
            c == ']' -> take(Tok.RBRACK, 1)
            c == '{' -> take(Tok.LBRACE, 1)
            c == '}' -> take(Tok.RBRACE, 1)
            c == ',' -> take(Tok.COMMA, 1)
            c == ';' -> take(Tok.SEMI, 1)
            c == '|' -> take(Tok.BAR, 1)
            c == '@' -> take(Tok.AT, 1)
            c == '+' -> take(Tok.PLUS, 1)
            c == '-' -> take(Tok.MINUS, 1)
            c == '*' && peek(1) == '*' -> take(Tok.POW, 2)
            c == '*' -> take(Tok.STAR, 1)
            c == '/' -> take(Tok.SLASH, 1)
            c == '\\' -> take(Tok.BACKSLASH, 1)
            c == '=' && peek(1) == '=' -> take(Tok.EQ, 2)
            c == '=' -> take(Tok.EQ, 1)
            c == '!' && peek(1) == '=' -> take(Tok.NE, 2)
            c == '<' && peek(1) == '>' -> take(Tok.NE, 2)
            c == '<' && peek(1) == '=' -> take(Tok.LE, 2)
            c == '<' -> take(Tok.LT, 1)
            c == '>' && peek(1) == '=' -> take(Tok.GE, 2)
            c == '>' -> take(Tok.GT, 1)
            else -> fail("unexpected character '$c'")
        }
    }

    private fun string(startLine: Int, startCol: Int): Token {
        advance() // opening quote
        val sb = StringBuilder()
        while (true) {
            if (pos >= src.length) raise.raise(KaspError.ParseError(startLine, startCol, "unterminated string"))
            when (val c = advance()) {
                '"' -> return Token(Tok.STRING, sb.toString(), startLine, startCol)
                '\\' -> when (val e = if (pos < src.length) advance() else fail("unterminated escape")) {
                    'n' -> sb.append('\n')
                    't' -> sb.append('\t')
                    '"' -> sb.append('"')
                    '\\' -> sb.append('\\')
                    else -> fail("unknown escape '\\$e'")
                }
                else -> sb.append(c)
            }
        }
    }
}
