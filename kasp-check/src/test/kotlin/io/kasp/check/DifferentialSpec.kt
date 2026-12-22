package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import java.io.File
import kotlin.random.Random

/**
 * What the plug-in reports as an error is an error when the module is solved: random modules, their texts
 * split into `+`, `+=`, `rules`, concatenations, `trimIndent`, `trimMargin`, `const val`s and templates with
 * holes of type `Int` and `String`, are compiled with the plug-in and solved by kasp. A syntax error found at
 * compile time is a parse error at run time, since kasp parses the whole program first.
 *
 * Each module's texts hold whole statements once the templates are filled in (the contract the checks rely
 * on), except that some modules split a statement between two texts that the compiler knows, which the
 * plug-in must see and not report as an error.
 */
class DifferentialSpec : FunSpec({
    val seed = 18L + (System.getProperty("kasp.fuzz.seedOffset")?.toLong() ?: 0L)
    val cases = 400 * (System.getProperty("kasp.fuzz.factor")?.toInt() ?: 1)

    test("every module the plug-in reports an error for fails when solved ($cases modules)") {
        val random = Random(seed)
        val modules = (0 until cases).map { Generator(random).module(it) }
        fun compile(cases: List<Module>) = Compiler.compile(cases.associate { "Case${it.index}.kt" to it.kotlin() }, listOf("-Xreport-all-warnings"))
        fun case(d: Diagnostic) = File(d.file).name.removePrefix("Case").removeSuffix(".kt").toInt()
        // All cases in one compilation: some text ends inside a statement, so only KASP_INCOMPLETE warnings come.
        val all = compile(modules)
        all.filter { it.isError && it.name == null }.map { "$it\n${modules[case(it)].kotlin()}" }.shouldBeEmpty()
        all.filter { it.name != null && it.name != "KASP_INCOMPLETE" }.map { "$it\n${modules[case(it)].kotlin()}" }.shouldBeEmpty()
        // No KASP_INCOMPLETE for a text that kasp's parser reads on its own at run time (then it holds whole
        // statements), unless a String hole's value could open or close a string, comment or bracket (which the
        // plug-in assumes it does not).
        all.filter { it.name == "KASP_INCOMPLETE" }.mapNotNull { d ->
            val module = modules[case(d)]
            val j = module.fragmentAt(d.line)
            val text = module.texts()[j]
            val fragment = module.fragments[j]
            val endsInside = either { parseProgram(text) }.isLeft()
            val stateHoles = fragment.all.any { it is Part.StringHole && it.value.any { c -> c in "\"%[]*" } }
            if (endsInside || stateHoles) null else "$d: the text ends with whole statements at run time:\n$text\n${module.kotlin()}"
        }.shouldBeEmpty()
        val open = all.filter { it.name == "KASP_INCOMPLETE" }.map { case(it) }.toSet()
        // Then the cases without such a text, together: they are checked.
        val diagnostics = compile(modules.filter { it.index !in open })
        diagnostics.filter { it.isError && it.name == null || it.name == "KASP_CHECK_FAILED" }.map { "$it\n${modules[case(it)].kotlin()}" }.shouldBeEmpty()
        val byCase = diagnostics.filter { it.name != null }.groupBy { case(it) } + all.filter { it.name != null }.groupBy { case(it) }

        val wrong = ArrayList<String>()
        var failing = 0
        var reported = 0
        var warned = 0
        for (module in modules) {
            val found = byCase[module.index].orEmpty()
            val outcome = module.solve()
            if (outcome != null) failing++
            if (found.any { it.name == "KASP_INCOMPLETE" }) warned++
            val errors = found.filter { it.isError }
            if (errors.isEmpty()) continue
            reported++
            val syntax = errors.any { it.name == "KASP_SYNTAX" }
            if (outcome == null || syntax && outcome !is KaspError.ParseError) {
                wrong += "Case${module.index}: plug-in $errors, run time ${outcome?.message ?: "no error"}\n${module.kotlin()}\n" +
                    module.texts().joinToString("\n---\n")
            }
        }
        println("differential: $cases modules, $failing fail when solved, $reported with errors at compile time, $warned with a text that ends inside a statement")
        wrong.shouldBeEmpty()
        reported shouldBeGreaterThan cases / 10
    }
})

/** A part of a module text: constant text, or a template hole of type Int or String with its value. */
private sealed interface Part {
    data class Text(val text: String) : Part
    data class IntHole(val value: Int) : Part
    data class StringHole(val value: String) : Part
    data class BoolHole(val value: Boolean) : Part
}

/**
 * How a text is written in Kotlin. TRIM and INDENT_PLUS are a trimmed text followed by more text:
 * `+(" a ".trim() + "b")` and `+("""..a..""".trimIndent() + "b")`, where trimming changes what the two
 * parts make together.
 */
private enum class Form { PLUS, RAW, INDENT, MARGIN, RULES, ASSIGN, CONCAT, CONST, TRIM, INDENT_PLUS }

private val TRIMS = listOf("trim", "trimStart", "trimEnd")

/** A text: [parts], and for TRIM and INDENT_PLUS the [tail] after the trimmed parts, the white space [pad] around them and which [trim]. */
private class Fragment(val parts: List<Part>, val form: Form, val tail: List<Part> = emptyList(), val pad: String = "", val trim: String = "trim") {
    val all: List<Part> get() = parts + tail
    val value: String get() = valueOf(all)
    val head: String get() = valueOf(parts)
    val rest: String get() = valueOf(tail)

    private fun valueOf(ps: List<Part>) = ps.joinToString("") { p -> when (p) { is Part.Text -> p.text; is Part.IntHole -> p.value.toString(); is Part.BoolHole -> p.value.toString(); is Part.StringHole -> p.value } }
}

private class Module(val index: Int, val schemas: List<List<String>>, val fragments: List<Fragment>) {
    private val holes = fragments.flatMap { f -> f.all.filter { it !is Part.Text } }

    /** The texts as the module gets them at run time. */
    fun texts(): List<String> = fragments.map { f ->
        when (f.form) {
            Form.INDENT -> indented(f.value).trimIndent()
            Form.MARGIN -> margined(f.value).trimMargin()
            Form.TRIM -> (f.pad + f.head + f.pad).let {
                when (f.trim) {
                    "trimStart" -> it.trimStart()
                    "trimEnd" -> it.trimEnd()
                    else -> it.trim()
                }
            } + f.rest
            Form.INDENT_PLUS -> indented(f.head).trimIndent() + f.rest
            else -> f.value
        }
    }

    /** The error of solving the module, or null. */
    fun solve(): KaspError? {
        val module = AspModule()
        schemas.forEach { module.schema(it[0], *it.drop(1).toTypedArray()) }
        texts().forEach { module.rules(it) }
        return try {
            either { module.solve(SolveOptions(models = 1)).firstOrNull() }.leftOrNull()
        } catch (e: RuntimeException) {
            KaspError.GroundingError("exception $e")
        }
    }

    /** The index of the fragment that is written on [line] of [kotlin]. */
    fun fragmentAt(line: Int): Int {
        kotlin()
        return fragmentLines.indexOfFirst { line in it }.also { require(it >= 0) { "no fragment on line $line" } }
    }

    private val fragmentLines = ArrayList<IntRange>()

    fun kotlin(): String = buildString {
        fragmentLines.clear()
        appendLine("package cases")
        appendLine("import io.kasp.aspModule")
        val constants = fragments.withIndex().filter { it.value.form == Form.CONST }
        for ((i, f) in constants) appendLine("const val C${index}_$i = \"${escaped(f.value)}\"")
        val parameters = holes.withIndex().joinToString(", ") { (i, h) -> "p$i: ${when (h) { is Part.IntHole -> "Int"; is Part.BoolHole -> "Boolean"; else -> "String" }}" }
        appendLine("fun case$index($parameters) = aspModule {")
        appendLine("    val m = this")
        for (s in schemas) appendLine("    schema(${s.joinToString(", ") { "\"$it\"" }})")
        var hole = 0
        for ((i, f) in fragments.withIndex()) {
            fun template(raw: Boolean, parts: List<Part> = f.parts, text: (String) -> String = { it }) = parts.joinToString("") { p ->
                when (p) {
                    is Part.Text -> if (raw) text(p.text) else escaped(p.text)
                    else -> "\${p${hole++}}"
                }
            }
            val line = when (f.form) {
                Form.PLUS -> "+\"${template(false)}\""
                Form.RAW -> "+\"\"\"${template(true)}\"\"\""
                Form.INDENT -> "+\"\"\"${indented(template(true))}\"\"\".trimIndent()"
                Form.MARGIN -> "+\"\"\"${margined(template(true))}\"\"\".trimMargin()"
                Form.RULES -> "rules(\"${template(false)}\")"
                Form.ASSIGN -> "m += \"${template(false)}\""
                Form.CONCAT -> {
                    val all = template(false)
                    val cut = splitPoint(all)
                    "+(\"${all.substring(0, cut)}\" + \"${all.substring(cut)}\")"
                }
                Form.CONST -> "+C${index}_$i"
                Form.TRIM -> {
                    val head = escaped(f.pad) + template(false) + escaped(f.pad)
                    "+(\"$head\".${f.trim}() + \"${template(false, f.tail)}\")"
                }
                Form.INDENT_PLUS -> {
                    val head = indented(template(true))
                    "+(\"\"\"$head\"\"\".trimIndent() + \"${template(false, f.tail)}\")"
                }
            }
            val first = count { it == '\n' } + 1
            appendLine("    $line")
            fragmentLines += first..count { it == '\n' }
        }
        appendLine("}")
    }

    /** A place to split an escaped template into two string literals: not inside an escape or a hole. */
    private fun splitPoint(s: String): Int {
        val safe = ArrayList<Int>()
        var i = 0
        while (i <= s.length) {
            safe += i
            i += when {
                i == s.length -> 1
                s[i] == '\\' -> 2 // an escape
                s.startsWith("\${", i) -> s.indexOf('}', i) + 1 - i // a hole
                else -> 1
            }
        }
        return safe[(index * 7919) % safe.size]
    }

    companion object {
        fun escaped(s: String): String = buildString {
            for (c in s) when (c) {
                '\\' -> append("\\\\")
                '"' -> append("\\\"")
                '$' -> append("\\$")
                '\n' -> append("\\n")
                '\t' -> append("\\t")
                '\r' -> append("\\r")
                else -> append(c)
            }
        }

        fun indented(s: String): String = "\n" + s.lines().joinToString("\n") { "        $it" } + "\n    "

        fun margined(s: String): String = "\n" + s.lines().joinToString("\n") { "        |$it" } + "\n    "
    }
}

private val BOOLEAN = Regex("^(true|false)(?![A-Za-z0-9_'])")

private val VALUE_AT_END = Regex("""\s*\[(true|false|free)]\s*$""")

/** The inside of an ASP string, block comment or line comment. */
private val INSIDE = Regex("\"([^\"\n]*)\"|%\\*(.*?)\\*%|%([^*\n][^\n]*)")

/**
 * Random ASP programs with errors of every kind the checks find, and near misses. Every other module is
 * careful: its statements are safe and well formed, but for a few mutated ones, so that many modules solve.
 */
private class Generator(val random: Random) {
    private var careful = false

    private val variables = listOf("X", "Y", "Z")
    private val constants = listOf("a", "b", "1", "2", "\"a.b\"", "n")

    private fun <T> pick(xs: List<T>): T = xs[random.nextInt(xs.size)]
    private fun chance(p: Double) = random.nextDouble() < p

    private fun term(): String = if (chance(0.6)) pick(variables) else pick(constants)

    private fun atom(): String = when (random.nextInt(8)) {
        0 -> "p(${term()})"
        1 -> "q(${term()},${term()})"
        2 -> "r(${term()})"
        3 -> "s"
        4 -> "person(name: ${term()})"
        5 -> "person(age: ${term()}, name: ${term()})"
        6 -> "p(${term()}+1)"
        else -> "-p(${term()})"
    }

    private fun literal(): String = when (random.nextInt(10)) {
        in 0..4 -> atom()
        5, 6 -> "not ${atom()}"
        7 -> "${pick(variables)} ${pick(listOf("<", "=", "!=", ">="))} ${term()}"
        8 -> "${pick(variables)} = #count{ ${pick(variables)} : ${atom()} }"
        else -> "#${pick(listOf("count", "sum", "max"))}{ ${pick(variables)} : ${atom()} }${if (chance(0.8)) " > 0" else ""}"
    }

    private fun body(): String = (1..random.nextInt(1, 4)).joinToString(", ") { literal() }

    private fun statement(): String = when (random.nextInt(16)) {
        0 -> "p(${pick(constants)})."
        1 -> "q(${pick(constants)};${pick(constants)}, 1..2)."
        2, 3, 4 -> "${atom()} :- ${body()}."
        5 -> "${atom()} | ${atom()} :- ${body()}."
        6 -> "{ ${atom()} : ${atom()} } ${if (chance(0.5)) "1 " else ""}:- ${body()}."
        7 -> ":- ${body()}."
        8 -> ":~ ${body()}. [1@1, ${pick(listOf(term(), "true", "false"))}]"
        9 -> "#show p/1."
        10 -> if (chance(0.5)) "#const n = 2." else "#const n = ${pick(variables)}."
        11 -> "#external p(${term()}) : ${atom()}. [${pick(listOf("true", "false", "free"))}]"
        12 -> "[e.p](${term()}) :- ${atom()}."
        13 -> "#include \"x.lp\"."
        14 -> "% a comment. with dots\n"
        else -> "%* a block. comment *% ${atom()} :- ${body()}."
    }

    /** A literal over X and Y, which `q(X,Y)` binds. */
    private fun safeLiteral(): String = when (random.nextInt(8)) {
        0 -> "not r(X)"
        1 -> "X != Y"
        2 -> "Z = #count{ W : q(X,W) }"
        3 -> "#sum{ W : q(W,Y) } > 0"
        4 -> "person(name: X)"
        5 -> "Y < 2"
        6 -> "-p(Y)"
        else -> "p(X+1)"
    }

    private fun safeBody(): String = (listOf("q(X,Y)") + (0 until random.nextInt(3)).map { safeLiteral() }).joinToString(", ")

    private fun safeStatement(): String = when (random.nextInt(14)) {
        0 -> "q(${pick(listOf("1", "2", "a"))},${pick(listOf("1", "2", "b"))})."
        1 -> "p(1..2). q(a;b, 1)."
        2, 3 -> "${pick(listOf("p(X)", "r(Y)", "-p(X)", "s"))} :- ${safeBody()}."
        4 -> "p(X) | r(Y) :- ${safeBody()}."
        5 -> "{ r(W) : q(X,W) } 1 :- ${safeBody()}."
        6 -> ":- ${safeBody()}, X = Y."
        7 -> ":~ ${safeBody()}. [1@1, ${pick(listOf("X", "true"))}]"
        8 -> "#show p/1."
        9 -> "#const n = 2."
        10 -> "#external e(X) : q(X,Y). [${pick(listOf("true", "false"))}]"
        11 -> "person(name: X, age: Y) :- ${safeBody()}."
        12 -> "% a comment. with dots\n"
        else -> "%* a block. comment *% p(X) :- ${safeBody()}, person(age: Y, name: X)."
    }

    /** A statement, sometimes with a character dropped or added. */
    private fun mutated(): String {
        val s = if (careful) safeStatement() else statement()
        if (!chance(if (careful) 0.03 else 0.15)) return s
        val at = random.nextInt(s.length)
        return if (chance(0.5)) s.removeRange(at, at + 1) else s.substring(0, at) + pick(listOf("(", ")", ".", ",", "\"", "%", "&", ":-", "{")) + s.substring(at)
    }

    fun module(index: Int): Module {
        careful = index % 2 == 1
        val statements = (1..random.nextInt(1, 7)).map { mutated() }
        // Whole statements per text, or (sometimes) a split inside a statement in text the compiler knows.
        val texts = ArrayList<String>()
        var i = 0
        while (i < statements.size) {
            val n = random.nextInt(1, 4).coerceAtMost(statements.size - i)
            texts += statements.subList(i, i + n).joinToString(if (chance(0.5)) " " else "\n")
            i += n
        }
        // Sometimes the value of an #external at the end of a text starts the next one: `+"[true] :~ q. [1]"`.
        for (k in 0 until texts.size - 1) {
            val value = VALUE_AT_END.find(texts[k])
            if (value != null && chance(0.5)) {
                texts[k] = texts[k].substring(0, value.range.first)
                texts[k + 1] = value.value.trim() + " " + texts[k + 1]
            }
        }
        val split = chance(0.1) && texts.any { it.length > 3 }
        if (split) {
            val k = texts.indices.filter { texts[it].length > 3 }.let { pick(it) }
            val at = random.nextInt(1, texts[k].length - 1)
            texts.add(k + 1, texts[k].substring(at))
            texts[k] = texts[k].substring(0, at)
        }
        val fragments = texts.mapIndexed { j, t ->
            val form = Form.entries[random.nextInt(Form.entries.size)]
            val constant = form == Form.CONST || form == Form.MARGIN || split
            fun parts(x: String) = if (constant) listOf(Part.Text(x)) else templated(x)
            if (form == Form.TRIM || form == Form.INDENT_PLUS) {
                val at = random.nextInt(t.length + 1)
                val pad = if (form == Form.TRIM) pick(listOf(" ", "\n", "\r", "\t", "  \n  ", "\r\n")) else ""
                Fragment(parts(t.substring(0, at)), form, parts(t.substring(at)), pad, pick(TRIMS))
            } else {
                Fragment(parts(t), form)
            }
        }
        return Module(index, listOf(listOf("person", "name", "age")), fragments)
    }

    /** [text] with some numbers as Int holes and some pieces of text as String holes, filled in with the same text. */
    private fun templated(text: String): List<Part> {
        // Sometimes a String hole inside an ASP string or comment: `person("$name").`, `%* about $who *%`.
        val insides = INSIDE.findAll(text).flatMap { m -> m.groups.drop(1).filterNotNull().filter { it.value.isNotEmpty() }.map { it.range } }.toList()
        val forced = if (insides.isNotEmpty() && chance(0.4)) {
            val r = pick(insides)
            val a = random.nextInt(r.first, r.last + 1)
            a..random.nextInt(a, r.last + 1)
        } else {
            null
        }
        val parts = ArrayList<Part>()
        var i = 0
        while (i < text.length) {
            val number = Regex("^-?[0-9]+").find(text.substring(i))
            when {
                forced != null && i == forced.first -> {
                    parts += Part.StringHole(text.substring(forced))
                    i = forced.last + 1
                }
                BOOLEAN.find(text.substring(i)) != null && (i == 0 || !text[i - 1].isLetterOrDigit() && text[i - 1] != '_') && chance(0.6) -> {
                    val value = BOOLEAN.find(text.substring(i))!!.value
                    parts += Part.BoolHole(value.toBoolean())
                    i += value.length
                }
                number != null && chance(0.3) -> {
                    parts += Part.IntHole(number.value.toInt())
                    i += number.value.length
                }
                chance(0.03) -> {
                    val end = minOf(text.length, i + random.nextInt(1, 12))
                    parts += Part.StringHole(text.substring(i, end))
                    i = end
                }
                else -> {
                    val last = parts.lastOrNull()
                    if (last is Part.Text) parts[parts.lastIndex] = Part.Text(last.text + text[i]) else parts += Part.Text(text[i].toString())
                    i++
                }
            }
        }
        return parts
    }
}
