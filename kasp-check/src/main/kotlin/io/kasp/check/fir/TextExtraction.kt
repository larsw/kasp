package io.kasp.check.fir

import io.kasp.check.AspText
import io.kasp.check.Piece
import io.kasp.check.StatementChecks
import io.kasp.check.trim
import io.kasp.check.trimIndent
import io.kasp.check.trimMargin
import org.jetbrains.kotlin.KtSourceElement
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.declarations.utils.isConst
import org.jetbrains.kotlin.fir.expressions.FirExpression
import org.jetbrains.kotlin.fir.expressions.FirFunctionCall
import org.jetbrains.kotlin.fir.expressions.FirLiteralExpression
import org.jetbrains.kotlin.fir.expressions.FirPropertyAccessExpression
import org.jetbrains.kotlin.fir.expressions.FirStringConcatenationCall
import org.jetbrains.kotlin.fir.expressions.arguments
import org.jetbrains.kotlin.fir.references.toResolvedCallableSymbol
import org.jetbrains.kotlin.fir.references.toResolvedPropertySymbol
import org.jetbrains.kotlin.fir.types.ConeClassLikeType
import org.jetbrains.kotlin.fir.resolve.fullyExpandedType
import org.jetbrains.kotlin.fir.types.resolvedType
import org.jetbrains.kotlin.text
import org.jetbrains.kotlin.types.ConstantValueKind

/**
 * The text of a String expression as far as the compiler knows it: string literals with the source offset of
 * each character (inside raw and escaped strings), constants (`const val`, literals of other types, and
 * concatenations of them) at the place they are used, and holes for the rest, numeric if their type is a
 * non-null `Int`, `Long`, `Short`, `Byte` or `Boolean`. `trimIndent()`, `trimMargin()`, `trim()`, `trimStart()`
 * and `trimEnd()` are applied as the standard library does; they are not neutral, since the text may go on
 * after them (a '%' comment that loses its line break runs into the next text). With a hole in the text that
 * is not numeric, their result is one hole.
 */
internal class TextExtraction(private val session: FirSession) {
    fun text(e: FirExpression, depth: Int = 0): AspText {
        if (depth > MAX_DEPTH) return hole(e)
        when (e) {
            is FirLiteralExpression -> if (e.kind == ConstantValueKind.String) return AspText(listOf(literal(e, raw = null)))
            is FirStringConcatenationCall -> {
                val raw = e.source?.let { isRaw(it.text) } ?: return hole(e)
                return AspText(
                    e.arguments.flatMap { a ->
                        if (a is FirLiteralExpression && a.kind == ConstantValueKind.String) {
                            // A part of the template, or a whole literal that `+` concatenates.
                            val whole = a.source?.text?.let { it.dropWhile { c -> c == '$' }.startsWith("\"") } == true
                            listOf(literal(a, if (whole) null else raw))
                        } else {
                            text(a, depth + 1).pieces
                        }
                    },
                )
            }
            is FirFunctionCall -> call(e, depth)?.let { return it }
            else -> Unit
        }
        return constant(e, depth)?.let { value -> known(value, e) } ?: hole(e)
    }

    private fun call(e: FirFunctionCall, depth: Int): AspText? {
        val id = e.calleeReference.toResolvedCallableSymbol()?.callableId ?: return null
        val name = id.callableName.asString()
        val receiver = e.extensionReceiver ?: e.explicitReceiver ?: return null
        val args = e.arguments
        return when {
            id.classId == null && id.packageName.asString() == "kotlin.text" && args.isEmpty() &&
                name in TRIMS && receiver.isString() -> {
                    val text = text(receiver, depth + 1)
                    when (name) {
                        "trimIndent" -> text.trimIndent()
                        "trimStart" -> text.trim(end = false)
                        "trimEnd" -> text.trim(start = false)
                        else -> text.trim()
                    } ?: hole(e, text)
                }
            id.classId == null && id.packageName.asString() == "kotlin.text" && name == "trimMargin" && receiver.isString() -> {
                val prefix = if (args.isEmpty()) "|" else args.singleOrNull()?.let { constant(it, depth + 1) } ?: return hole(e, text(receiver, depth + 1))
                text(receiver, depth + 1).let { it.trimMargin(prefix) ?: hole(e, it) }
            }
            id.classId?.asString() == "kotlin/String" && name == "plus" && args.size == 1 ->
                text(receiver, depth + 1) + text(args.single(), depth + 1)
            else -> null
        }
    }

    fun FirExpression.isString(): Boolean =
        (resolvedType.fullyExpandedType(session) as? ConeClassLikeType)?.let {
            !it.isMarkedNullable && it.lookupTag.classId.asString() == "kotlin/String"
        } == true

    /** The value of a compile-time constant of type String; null if [e] is none. */
    fun constantString(e: FirExpression): String? = if (e.isString()) constant(e, 0) else null

    /** The value of a compile-time constant, as string templates render it; null if [e] is none. */
    private fun constant(e: FirExpression, depth: Int): String? {
        if (depth > MAX_DEPTH) return null
        return when (e) {
            is FirLiteralExpression -> when (e.kind) {
                ConstantValueKind.String, ConstantValueKind.Char, ConstantValueKind.Boolean, ConstantValueKind.Int,
                ConstantValueKind.Long, ConstantValueKind.Short, ConstantValueKind.Byte,
                -> e.value?.toString()
                ConstantValueKind.Null -> "null"
                else -> null
            }
            is FirStringConcatenationCall -> buildString { for (a in e.arguments) append(constant(a, depth + 1) ?: return null) }
            is FirPropertyAccessExpression -> {
                val property = e.calleeReference.toResolvedPropertySymbol() ?: return null
                if (!property.isConst) return null
                property.resolvedInitializer?.let { constant(it, depth + 1) }
            }
            is FirFunctionCall -> {
                val id = e.calleeReference.toResolvedCallableSymbol()?.callableId ?: return null
                val receiver = e.explicitReceiver ?: return null
                if (id.classId?.asString() != "kotlin/String" || id.callableName.asString() != "plus") return null
                (constant(receiver, depth + 1) ?: return null) + (constant(e.arguments.singleOrNull() ?: return null, depth + 1) ?: return null)
            }
            else -> null
        }
    }

    private fun known(value: String, e: FirExpression): AspText {
        val source = e.source ?: return hole(e)
        return AspText(listOf(Piece.Known.at(value, source.startOffset, source.endOffset)))
    }

    /** A hole for [e]; [from] is the text it was made from, if it is a trimmed text with a hole in it. */
    private fun hole(e: FirExpression, from: AspText? = null): AspText {
        val type = e.resolvedType.fullyExpandedType(session) as? ConeClassLikeType
        val numeric = type != null && !type.isMarkedNullable && type.lookupTag.classId.asString() in NUMERIC
        val neutral = from == null || from.pieces.all { p ->
            when (p) {
                is Piece.Known -> p.text.none { it in StatementChecks.PAIRED }
                is Piece.Hole -> p.neutral
            }
        }
        val source = e.source
        val boolean = numeric && type?.lookupTag?.classId?.asString() == "kotlin/Boolean"
        return AspText(listOf(Piece.Hole(numeric, source?.startOffset ?: -1, source?.endOffset ?: -1, neutral, boolean)))
    }

    /**
     * A string literal, a whole one or a part of a template (then [raw] says whether the template is a raw
     * string), with the source range of each character of its value. If the source cannot be read so that it
     * gives the value, every character gets the range of the whole literal.
     */
    private fun literal(e: FirLiteralExpression, raw: Boolean?): Piece.Known {
        val value = e.value as String
        val source = e.source ?: return Piece.Known.at(value, -1, -1)
        val whole = Piece.Known.at(value, source.startOffset, source.endOffset)
        val code = source.text.toString()
        val (body, offset, escaped) = when {
            raw != null -> Triple(code, source.startOffset, !raw)
            else -> {
                val dollars = code.takeWhile { it == '$' }.length
                val quote = if (code.startsWith("\"\"\"", dollars)) 3 else if (code.startsWith("\"", dollars)) 1 else return whole
                if (code.length < dollars + 2 * quote) return whole
                Triple(code.substring(dollars + quote, code.length - quote), source.startOffset + dollars + quote, quote == 1)
            }
        }
        val starts = IntArray(value.length)
        val ends = IntArray(value.length)
        var r = 0
        for (v in value.indices) {
            if (r >= body.length) return whole
            val (char, length) = if (escaped && body[r] == '\\') unescape(body, r) ?: return whole else body[r] to 1
            if (char != value[v]) return whole
            starts[v] = offset + r
            ends[v] = offset + r + length
            r += length
        }
        return if (r == body.length) Piece.Known(value, starts, ends) else whole
    }

    /** The character of the escape at [at] in an escaped string, and its length in the source. */
    private fun unescape(body: String, at: Int): Pair<Char, Int>? = when (val c = body.getOrNull(at + 1)) {
        't' -> '\t' to 2
        'b' -> '\b' to 2
        'n' -> '\n' to 2
        'r' -> '\r' to 2
        '\'', '"', '\\', '$' -> c to 2
        'u' -> body.substring(at + 2, minOf(at + 6, body.length)).toIntOrNull(16)?.let { it.toChar() to 6 }
        else -> null
    }

    private fun isRaw(code: CharSequence): Boolean = code.dropWhile { it == '$' }.startsWith("\"\"\"")

    private companion object {
        const val MAX_DEPTH = 32
        val TRIMS = setOf("trimIndent", "trim", "trimStart", "trimEnd")
        val NUMERIC = setOf("kotlin/Int", "kotlin/Long", "kotlin/Short", "kotlin/Byte", "kotlin/Boolean")
    }
}

/** The value of [e] if it is a String constant (a literal, a `const val`, a concatenation of them). */
internal fun constantString(e: FirExpression, session: FirSession): String? = TextExtraction(session).constantString(e)
