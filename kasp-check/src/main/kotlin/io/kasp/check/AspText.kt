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
     * so that it cannot change where a statement, string or comment ends. A hole that is not numeric is
     * [neutral] unless it stands for text with known parts that hold a '"', '%', '[' or ']' (a trimmed text
     * with a hole in it), which may open or close a string, comment or bracket. A numeric hole that is a
     * [boolean] stands for `true` or `false`.
     */
    class Hole(val numeric: Boolean, val start: Int, val end: Int, val neutral: Boolean = true, val boolean: Boolean = false) : Piece {
        /**
         * The one character that stands for a numeric hole where the text is read: `0` for an integer, `b` for
         * a Boolean, which reads as `true` and `false` do (an identifier, so that `[b]` is an `#external` value
         * and `${b}X` one token).
         */
        val placeholder: Char get() = if (boolean) 'b' else '0'
    }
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
                    text.append(piece.placeholder)
                    starts += piece.start
                    ends += piece.end
                }
            }
        }
        return Assembled(text.toString(), starts.toIntArray(), ends.toIntArray(), holes, truncated)
    }

    /** The text with each numeric hole as its [placeholder][Piece.Hole.placeholder] and each other hole as a space. */
    internal fun withHolesAsSpaces(): String = pieces.joinToString("") { p ->
        when (p) {
            is Piece.Known -> p.text
            is Piece.Hole -> if (p.numeric) p.placeholder.toString() else " "
        }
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
 * The characters of a text without holes that are not numeric, each with its source range; a numeric hole is
 * one character, its placeholder. A numeric hole's text is never empty and never holds white space, so the
 * standard library's trimming functions treat it as they treat its placeholder: as one non-white character.
 */
private class Cells(val chars: String, val starts: IntArray, val ends: IntArray, val holes: Array<Piece.Hole?>) {
    val hole: BooleanArray = BooleanArray(holes.size) { holes[it] != null }

    /**
     * The text of the characters at [indices], in their order. A negative index `-t - 1` is a '\n' that
     * joins two lines, with the source range of the line terminator at `t`.
     */
    fun text(indices: List<Int>): AspText {
        val pieces = ArrayList<Piece>()
        val run = StringBuilder()
        val runStarts = ArrayList<Int>()
        val runEnds = ArrayList<Int>()
        fun flush() {
            if (run.isNotEmpty()) pieces += Piece.Known(run.toString(), runStarts.toIntArray(), runEnds.toIntArray())
            run.clear(); runStarts.clear(); runEnds.clear()
        }
        for (i in indices) {
            if (i >= 0 && hole[i]) {
                flush()
                pieces += holes[i]!!
            } else {
                // A negative index -t-1 is a line break that stands for the line terminator at t.
                val at = if (i < 0) -i - 1 else i
                run.append(if (i < 0) '\n' else chars[at])
                runStarts += starts[at]
                runEnds += ends[at]
            }
        }
        flush()
        return AspText(pieces)
    }

    /** The lines as `lines()` splits them, at "\r\n", "\n" and "\r": each a range of characters. */
    fun lines(): List<IntRange> {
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
        return lines
    }

    /**
     * The standard library's `reindent` with an empty new indent: the first and last line are dropped if
     * blank, every other line loses the number of leading characters [cut] gives, and the lines are joined
     * with '\n'. Null if [cut] gives null: the result depends on a hole.
     */
    fun reindent(cut: (IntRange) -> Int?): AspText? {
        val lines = lines()
        val out = ArrayList<Int>()
        var first = true
        for ((index, line) in lines.withIndex()) {
            if ((index == 0 || index == lines.lastIndex) && isBlank(line)) continue
            val drop = cut(line) ?: return null
            if (!first) out += -(line.first - 1) - 1 // the terminator before this line
            first = false
            for (k in line.first + drop..line.last) out += k
        }
        return text(out)
    }

    fun isBlank(range: IntRange): Boolean = range.all { chars[it].isWhitespace() }

    /** The number of leading white space characters in [line]. */
    fun indentWidth(line: IntRange): Int = line.indexOfFirst { !chars[it].isWhitespace() }.let { if (it < 0) line.count() else it }
}

private fun AspText.cells(): Cells? {
    val chars = StringBuilder()
    val starts = ArrayList<Int>()
    val ends = ArrayList<Int>()
    val holes = ArrayList<Piece.Hole?>()
    for (piece in pieces) when (piece) {
        is Piece.Known -> {
            chars.append(piece.text)
            starts += piece.starts.asList()
            ends += piece.ends.asList()
            repeat(piece.text.length) { holes += null }
        }
        is Piece.Hole -> {
            if (!piece.numeric) return null
            chars.append(piece.placeholder)
            starts += piece.start
            ends += piece.end
            holes += piece
        }
    }
    return Cells(chars.toString(), starts.toIntArray(), ends.toIntArray(), holes.toTypedArray())
}

/**
 * `String.trimMargin(marginPrefix)` as the Kotlin standard library computes it, keeping the source range of
 * each character; null if a hole that is not numeric is in the text, or a numeric one where the margin is
 * looked for.
 */
internal fun AspText.trimMargin(marginPrefix: String = "|"): AspText? {
    if (marginPrefix.isBlank()) return null
    val cells = cells() ?: return null
    return cells.reindent { line ->
        val nonWhite = line.indexOfFirst { !cells.chars[it].isWhitespace() }
        when {
            nonWhite < 0 -> 0
            (line.first + nonWhite until minOf(line.first + nonWhite + marginPrefix.length, line.last + 1)).any { cells.hole[it] } -> null
            cells.chars.startsWith(marginPrefix, line.first + nonWhite) && line.first + nonWhite + marginPrefix.length <= line.last + 1 ->
                nonWhite + marginPrefix.length
            else -> 0
        }
    }
}

/** `String.trimIndent()` as the Kotlin standard library computes it; null if a hole that is not numeric is in the text. */
internal fun AspText.trimIndent(): AspText? {
    val cells = cells() ?: return null
    val lines = cells.lines()
    val minIndent = lines.filter { !cells.isBlank(it) }.minOfOrNull { cells.indentWidth(it) } ?: 0
    return cells.reindent { line -> minOf(minIndent, line.count()) }
}

/** `String.trim()`, `trimStart()` or `trimEnd()`; null if a hole that is not numeric is in the text. */
internal fun AspText.trim(start: Boolean = true, end: Boolean = true): AspText? {
    val cells = cells() ?: return null
    val chars = cells.chars
    var from = 0
    var to = chars.length
    if (start) while (from < to && chars[from].isWhitespace()) from++
    if (end) while (to > from && chars[to - 1].isWhitespace()) to--
    return cells.text((from until to).toList())
}
