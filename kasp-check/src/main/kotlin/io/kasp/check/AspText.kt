package io.kasp.check

/** A part of the text given to a module, as far as the compiler knows it. */
internal sealed interface Piece {
    /**
     * Text the compiler knows: [text], and for each of its characters the source offsets it comes from,
     * from `starts[i]` (inclusive) to `ends[i]` (exclusive).
     */
    class Known(val text: String, val starts: IntArray, val ends: IntArray) : Piece {
        init {
            require(starts.size == text.length && ends.size == text.length)
        }

        companion object {
            /** [text] whose every character comes from the source range [start] to [end]. */
            fun at(text: String, start: Int, end: Int): Known =
                Known(text, IntArray(text.length) { start }, IntArray(text.length) { end })
        }
    }

    /**
     * A value known only at run time, at source offsets [start] to [end]. It is [numeric] if its text is an
     * integer or a Boolean (`-`, digits and lower-case letters, never a '.', quote, '%', bracket or white space),
     * so that it cannot change where a statement, string or comment ends.
     */
    class Hole(val numeric: Boolean, val start: Int, val end: Int) : Piece
}

/** The text of a `rules`, `+=` or `+` argument: its [pieces] in order. */
internal class AspText(val pieces: List<Piece>) {
    operator fun plus(other: AspText): AspText = AspText(pieces + other.pieces)

    /** The text up to the first hole that is not numeric, with each numeric hole replaced by `0`. */
    internal fun assemble(): Assembled {
        val text = StringBuilder()
        val starts = ArrayList<Int>()
        val ends = ArrayList<Int>()
        val holes = ArrayList<IntRange>()
        var truncated = false
        for (piece in pieces) {
            when (piece) {
                is Piece.Known -> {
                    text.append(piece.text)
                    starts += piece.starts.asList()
                    ends += piece.ends.asList()
                }
                is Piece.Hole -> {
                    if (!piece.numeric) {
                        truncated = true
                        break
                    }
                    holes += text.length..text.length
                    text.append('0')
                    starts += piece.start
                    ends += piece.end
                }
            }
        }
        return Assembled(text.toString(), starts.toIntArray(), ends.toIntArray(), holes, truncated)
    }

    companion object {
        /** A text that is one value known only at run time. */
        fun opaque(start: Int, end: Int): AspText = AspText(listOf(Piece.Hole(numeric = false, start, end)))
    }
}

/**
 * The text that can be checked: [text], the source range of each character, the characters that stand for
 * numeric holes, and whether a text that is not known followed (so that what comes after the last statement
 * is unknown).
 */
internal class Assembled(
    val text: String,
    val starts: IntArray,
    val ends: IntArray,
    val holes: List<IntRange>,
    val truncated: Boolean,
) {
    fun hasHole(range: IntRange): Boolean = holes.any { it.first in range }

    /** The source range of the characters [range]. */
    fun source(range: IntRange): IntRange = starts[range.first] until maxOf(ends[range.last], starts[range.first] + 1)
}

/**
 * `String.trimMargin(marginPrefix)` as the Kotlin standard library computes it, keeping the source range of
 * each character; null if the text has a hole, which could change the lines.
 */
internal fun AspText.trimMargin(marginPrefix: String = "|"): AspText? {
    if (marginPrefix.isBlank()) return null
    val known = pieces.map { it as? Piece.Known ?: return null }
    val chars = known.joinToString("") { it.text }
    val starts = known.flatMap { it.starts.asList() }
    val ends = known.flatMap { it.ends.asList() }
    // lines(): split at \r\n, \n and \r; each line is a range of characters, its terminator the character after.
    val lines = ArrayList<IntRange>()
    var lineStart = 0
    var i = 0
    while (i < chars.length) {
        val c = chars[i]
        if (c == '\n' || c == '\r') {
            lines += lineStart until i
            i += if (c == '\r' && chars.getOrNull(i + 1) == '\n') 2 else 1
            lineStart = i
        } else {
            i++
        }
    }
    lines += lineStart until chars.length
    val out = StringBuilder()
    val outStarts = ArrayList<Int>()
    val outEnds = ArrayList<Int>()
    var first = true
    for ((index, line) in lines.withIndex()) {
        val value = chars.substring(line.first, line.last + 1)
        if ((index == 0 || index == lines.lastIndex) && value.isBlank()) continue
        val nonWhite = value.indexOfFirst { !it.isWhitespace() }
        val from = if (nonWhite >= 0 && value.startsWith(marginPrefix, nonWhite)) line.first + nonWhite + marginPrefix.length else line.first
        if (!first) {
            // The line break joining the lines stands for the terminator before this line.
            val terminator = line.first - 1
            out.append('\n')
            outStarts += starts[terminator]
            outEnds += ends[terminator]
        }
        first = false
        for (k in from..line.last) {
            out.append(chars[k])
            outStarts += starts[k]
            outEnds += ends[k]
        }
    }
    return AspText(listOf(Piece.Known(out.toString(), outStarts.toIntArray(), outEnds.toIntArray())))
}
