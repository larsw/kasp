package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.SolveOptions
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import java.io.File
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files
import kotlin.random.Random

/**
 * Stage 2's checks against the schemas, tried on random classes and random modules that kasp then solves. A
 * module, in each form the plug-in follows, declares inputs, outputs, schemas and sources in a random order, inside and
 * outside branches, before and after an early `return`, through an alias, in a `run { }` or a `forEach { }`, and passes
 * itself to helpers that add declarations of their own; the function that returns it may add more. Its texts use the declared predicates
 * with the right and wrong arities and column names, in heads and bodies, in pools and with classical negation.
 *
 * Each module is built and solved with every value of its two flags: whatever the plug-in reports as an error
 * must fail every time. (Where kasp accepts the module for some value of the flags, nothing may be reported.)
 */
class SchemaDifferentialSpec : FunSpec({
    val seed = 18L + (System.getProperty("kasp.fuzz.seedOffset")?.toLong() ?: 0L)
    val cases = 300 * (System.getProperty("kasp.fuzz.factor")?.toInt() ?: 1)

    test("every error the plug-in finds against the schemas fails when the module is solved ($cases modules)") {
        val random = Random(seed)
        val classes = Classes(random)
        val modules = (0 until cases).map { Case(random, classes, it) }
        val dir = Files.createTempDirectory("kasp-schemas").toFile()
        try {
            val out = File(dir, "classes")
            val sources = mapOf("Classes.kt" to classes.source()) + modules.associate { "Case${it.index}.kt" to it.kotlin }
            System.getProperty("kasp.fuzz.dumpDir")?.let { d -> sources.forEach { (name, text) -> File(d, name).writeText(text) } }
            // As warnings, so that the classes are written; the errors are the findings other than these two.
            val diagnostics = Compiler.compile(sources, listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"), output = out)
            fun case(d: Diagnostic) = File(d.file).name.removePrefix("Case").removeSuffix(".kt").toIntOrNull()
            fun show(d: Diagnostic) = "$d\n${case(d)?.let { modules[it].kotlin } ?: classes.source()}"
            diagnostics.filter { it.isError && it.name == null || it.name == "KASP_CHECK_FAILED" || it.name == "KASP_INCOMPLETE" }.map(::show).shouldBeEmpty()
            val errors = diagnostics.filter { it.name != null }.groupBy { case(it)!! }

            val loader = URLClassLoader(arrayOf(out.toURI().toURL()), SchemaDifferentialSpec::class.java.classLoader)
            val trace = loader.loadClass("schemas.Trace")
            @Suppress("UNCHECKED_CAST")
            val hits = trace.getMethod("getHits").invoke(trace.getField("INSTANCE").get(null)) as MutableSet<Int>
            val error = trace.getDeclaredField("error").also { it.isAccessible = true }
            val wrong = ArrayList<String>()
            var failing = 0
            var reported = 0
            var dead = 0
            val missed = HashMap<String, Int>()
            val kinds = HashMap<String, Int>()
            val byForm = HashMap<Holder, Int>()
            val navigations = HashMap<String, Int>()
            val navigationForms = HashMap<Holder, Int>()
            for (module in modules) {
                val run = loader.loadClass("schemas.Case${module.index}Kt").getMethod("run${module.index}", Boolean::class.java, Boolean::class.java)
                // The outcome of each value of the flags, with the statements that ran (each has its Trace.hit).
                val runs = listOf(false to false, false to true, true to false, true to true).map { (a, b) ->
                    hits.clear()
                    error.set(null, null)
                    val built = try {
                        run.invoke(null, a, b) as AspModule
                    } catch (e: InvocationTargetException) {
                        throw AssertionError("Case${module.index} throws when built\n${module.kotlin}", e.targetException)
                    }
                    // A session case records the error of its session (opening it or an add) and returns an empty module.
                    ((error.get(null) as KaspError?) ?: solve(built)) to hits.toSet()
                }
                if (runs.all { it.first != null }) failing++
                val found = errors[module.index].orEmpty()
                if (found.isEmpty()) {
                    runs.mapNotNull { it.first }.distinct().forEach { e -> missed.merge(e::class.simpleName + ": " + e.message.replace(Regex("'[^']*'|\\d+"), "_").take(50), 1, Int::plus) }
                    continue
                }
                reported++
                if (!module.heldChain && found.any { it.name in STAGE_2 }) byForm.merge(module.holder, 1, Int::plus)
                found.filter { it.name == "KASP_NAVIGATION" }.forEach { navigations.merge(navigationOutcome(it.message), 1, Int::plus) }
                if (module.closed && !module.heldChain && found.any { it.name == "KASP_NAVIGATION" }) navigationForms.merge(module.holder, 1, Int::plus)
                val lines = module.kotlin.lines()
                for (d in found) {
                    kinds.merge(d.name!!, 1, Int::plus)
                    // A finding is about its statement: the module must fail whenever that statement runs.
                    // (the last Trace.hit before it on its line: an if-else line holds two statements).
                    val statement = HIT.findAll(lines[d.line - 1]).lastOrNull { it.range.first < d.column - 1 }?.groupValues?.get(1)?.toInt()
                    val relevant = runs.filter { statement == null || statement in it.second }
                    if (relevant.isEmpty()) dead++
                    if (relevant.any { it.first == null }) {
                        wrong += "Case${module.index}: plug-in $d, run time ${runs.map { (e, h) -> (e?.message ?: "no error") + " (ran: ${statement in h})" }}\n${module.kotlin}"
                    }
                }
            }
            println("schema differential: $cases modules, $failing always fail when solved, $reported with errors at compile time ($kinds), $dead in code that never runs; modules with stage-2 and 3 findings by form: $byForm; navigation findings: $navigations, closed modules with them by form: $navigationForms")
            println("not reported: ${missed.entries.sortedByDescending { it.value }.joinToString("\n")}")
            wrong.forEach { println("WRONG $it\n") }
            wrong.shouldBeEmpty()
            reported shouldBeGreaterThan cases / 8
            (kinds["KASP_ARITY"] ?: 0) shouldBeGreaterThan cases / 20
            (kinds["KASP_COLUMN"] ?: 0) shouldBeGreaterThan cases / 40
            (kinds["KASP_MAPPING"] ?: 0) shouldBeGreaterThan cases / 40
            (kinds["KASP_NAVIGATION"] ?: 0) shouldBeGreaterThan cases / 20
            // Every form the plug-in claims to follow gives findings: a form it never analyses fails here.
            for (form in Holder.entries) withClue(form) { (byForm[form] ?: 0) shouldBeGreaterThan cases / 60 }
            // And every kind of navigation error comes up.
            for (outcome in NAVIGATION_ERRORS) withClue(outcome) { (navigations[outcome] ?: 0) shouldBeGreaterThan 0 }
            // Navigation is checked in closed scopes of each form that makes a module (sessions are open).
            for (form in listOf(Holder.LAMBDA, Holder.CHAIN, Holder.VAL, Holder.LAMBDA_IN_VAL)) withClue("navigation in $form") {
                (navigationForms[form] ?: 0) shouldBeGreaterThan 0
            }
        } finally {
            dir.deleteRecursively()
        }
    }
})

private val STAGE_2 = setOf("KASP_ARITY", "KASP_COLUMN", "KASP_SCHEMA", "KASP_NAVIGATION", "KASP_MAPPING")

/** The kinds of navigation errors, by kasp's message. */
private val NAVIGATION_ERRORS = listOf("unknown root", "not mapped", "not an entity", "unknown step", "past a basic value", "transient", "arity")

private fun navigationOutcome(message: String): String = when {
    message.contains("no schema is known") -> "unknown root"
    message.contains("is not mapped to a class") -> "not mapped"
    message.contains("navigation must start from an entity") -> "not an entity"
    message.contains("has no column") -> "unknown step"
    message.contains("cannot navigate past a basic value") -> "past a basic value"
    message.contains("is transient") -> "transient"
    message.contains("is mapped with arity") -> "arity"
    else -> "other"
}

private val HIT = Regex("""Trace\.hit\((\d+)\)""")

private fun solve(module: AspModule): KaspError? = try {
    either { module.solve(SolveOptions(models = 1)).firstOrNull() }.leftOrNull()
} catch (e: RuntimeException) {
    KaspError.GroundingError("exception $e")
}

/** What the generator believes a class registers: the generator's guess guides the texts; kasp decides. */
private class ClassInfo(val name: String, val predicate: String, val columns: List<String>, val generated: Set<Int>, val key: List<String>?) {
    /** The names of the constructor parameters and of the association predicates: the steps of navigation paths. */
    val steps = ArrayList<String>()

    /** The other schemas registering this class registers: referenced entities, associations. */
    val extra = ArrayList<Pair<String, List<String>>>()
}

/** Random data classes in package `schemas`: basic values, enums, embedded values, entities, references, associations. */
private class Classes(private val random: Random) {
    private fun chance(p: Double) = random.nextDouble() < p
    private fun <T> pick(xs: List<T>): T = xs[random.nextInt(xs.size)]

    val count = 7
    val infos = arrayOfNulls<ClassInfo>(count)
    private val declarations = arrayOfNulls<String>(count)

    init {
        // Built from the last to the first: a class refers only to classes after it, so there are no cycles.
        for (i in count - 1 downTo 0) build(i)
    }

    private fun build(i: Int) {
        val entity = chance(0.45)
        val predicate = if (chance(0.2)) "kp$i" else "k$i"
        val parameters = ArrayList<String>()
        val columns = ArrayList<String>()
        val generated = HashSet<Int>()
        val extra = ArrayList<Pair<String, List<String>>>()
        val associations = ArrayList<String>()
        val steps = ArrayList<String>()
        if (entity) {
            parameters += "@AspId val id: ${pick(listOf("Int", "String", "Long"))}"
            generated += 0
            columns += "id"
            steps += "id"
        }
        repeat(random.nextInt(if (entity) 0 else 1, 4)) { j ->
            when (random.nextInt(10)) {
                in 0..3 -> {
                    val rename = chance(0.2)
                    val column = if (rename) "n${i}x$j" else "c$j"
                    parameters += (if (rename) "@AspColumn(\"$column\") " else "") + "val c$j: ${pick(listOf("Int", "String", "Long", "Color", "Int?"))}"
                    columns += column
                    steps += "c$j"
                }
                4 -> { parameters += "@AspTransient val x$j: Int = 0"; steps += "x$j" }
                in 5..7 -> if (i + 1 < count) {
                    val target = infos[random.nextInt(i + 1, count)]!!
                    parameters += "val r$j: ${target.name}${if (chance(0.2)) "?" else ""}"
                    steps += "r$j"
                    if (target.key != null) {
                        columns += if (target.key.size == 1) listOf("r$j") else target.key.map { "r$j.$it" }
                        extra += target.predicate to target.columns
                        extra += target.extra
                    } else {
                        columns += target.columns.map { "r$j.$it" }
                        extra += target.extra
                    }
                } else {
                    parameters += "val c$j: Int"
                    columns += "c$j"
                    steps += "c$j"
                }
                else -> if (entity) {
                    val element = if (chance(0.6) || i + 1 >= count) "String" else infos[random.nextInt(i + 1, count)]!!.name
                    val renamed = chance(0.3)
                    val map = chance(0.15)
                    val type = if (map) "Map<String, $element>" else "${pick(listOf("Set", "List"))}<$element>"
                    parameters += "@AspAssociation${if (renamed) "(\"as$i$j\")" else ""} val t$j: $type"
                    associations += if (renamed) "as$i$j" else "t$j"
                    steps += "t$j"
                    if (renamed) steps += "as$i$j"
                } else {
                    parameters += "val c$j: Boolean"
                    columns += "c$j"
                    steps += "c$j"
                }
            }
        }
        // A transient property of an entity: a navigation step kasp rejects.
        if (entity && chance(0.5)) {
            parameters += "@AspTransient val x9: Int = 0"
            steps += "x9"
        }
        for (a in associations) extra += a to listOf(predicate, a)
        val name = "K$i"
        val annotation = if (predicate == "kp$i") "@AspPredicate(\"kp$i\") " else ""
        declarations[i] = "${annotation}data class $name(${parameters.joinToString(", ")})"
        infos[i] = ClassInfo(name, predicate, columns, if (entity) generated else emptySet(), if (entity) listOf("id") else null).also {
            it.extra += extra
            it.steps += steps
        }
    }

    fun source(): String = buildString {
        appendLine("package schemas")
        appendLine("import io.kasp.mapping.AspAssociation")
        appendLine("import io.kasp.mapping.AspColumn")
        appendLine("import io.kasp.mapping.AspId")
        appendLine("import io.kasp.mapping.AspPredicate")
        appendLine("import io.kasp.mapping.AspTransient")
        appendLine("enum class Color { RED, GREEN }")
        appendLine("class Box<T>(val value: T)")
        appendLine("fun io.kasp.AspModule.addSource(p: String) = source(p, listOf(\"x\")) { emptyList() }")
        appendLine("object Trace { val hits = HashSet<Int>(); @JvmStatic var error: io.kasp.KaspError? = null; fun hit(i: Int) { hits += i } }")
        // Classes that kasp cannot map: a constructor parameter that is no property, a collection without association.
        appendLine("class F0(val a: Int, b: Int)")
        appendLine("data class F1(val tags: List<String>)")
        declarations.forEach { appendLine(it) }
    }
}

/**
 * The forms of module the plug-in follows: the receiver of `aspModule { }`, the same with calls chained on its result,
 * a `val` holding `AspModule()`, a `val` holding `aspModule { }`, and the increments of a session (`add { }`) made by
 * `m.session()` on such a `val` or by `Kasp.session(text)`.
 */
private enum class Holder { LAMBDA, CHAIN, VAL, LAMBDA_IN_VAL, SESSION, KASP_SESSION }

private class Case(private val random: Random, private val classes: Classes, val index: Int) {
    private fun chance(p: Double) = random.nextDouble() < p
    private fun <T> pick(xs: List<T>): T = xs[random.nextInt(xs.size)]

    val holder = pick(Holder.entries)

    private val session = holder == Holder.SESSION || holder == Holder.KASP_SESSION

    /**
     * Whether the module is solved where it is made and not returned: a closed scope, unless something in it escapes,
     * which [noEscapes] mostly avoids. Navigation and a missing schema are checked only in closed scopes.
     */
    val closed = !session && chance(0.5)
    private val noEscapes = closed && chance(0.75)

    /**
     * A `val` that holds the result of calls chained on the new module (`val mod = AspModule().input(...)`): not a form
     * the plug-in follows, so the uses of the `val` are not read; such modules do not count for the form's floor.
     */
    val heldChain = holder in listOf(Holder.VAL, Holder.LAMBDA_IN_VAL) && chance(if (closed) 0.1 else 0.3)

    /** A third of the modules are plain: declarations and texts only, in a closed scope. */
    private val plain = chance(0.35)
    private val predicates = listOf("p", "q", "r")

    /** What the generator believes each predicate's columns are, from the declarations it wrote (the first one). */
    private val believed = LinkedHashMap<String, List<String>>()
    private val generatedOf = HashMap<String, Set<Int>>()
    private val helpers = ArrayList<String>()
    private var hits = 0

    /** The names the generator believes are navigation roots (predicates of classes, aliases), with a class each. */
    private val roots = LinkedHashMap<String, ClassInfo?>()
    private var aliases = 0

    /** A call that records that the statement after it (on the same line) ran. */
    private fun hit() = "Trace.hit(${hits++}); "

    private fun believe(p: String, columns: List<String>, generated: Set<Int> = emptySet()) {
        if (p !in believed) {
            believed[p] = columns
            generatedOf[p] = generated
        }
    }

    private fun cls(): ClassInfo = classes.infos[random.nextInt(classes.count)]!!

    private fun believeClass(p: String, c: ClassInfo) {
        believe(p, c.columns, c.generated)
        c.extra.forEach { (q, cols) -> believe(q, cols) }
        roots.putIfAbsent(p, c)
        c.extra.forEach { roots.putIfAbsent(it.first, classes.infos.firstOrNull { k -> k!!.predicate == it.first }) }
    }

    /** A declaration, as a call on [receiver] ("" for the implicit receiver). */
    private fun declaration(receiver: String): String {
        val p = pick(predicates)
        val r = if (receiver.isEmpty()) "" else "$receiver."
        return when (random.nextInt(10)) {
            0, 1 -> cls().let { c -> believeClass(p, c); "${r}input(\"$p\", emptyList<${c.name}>())" }
            2 -> cls().let { c ->
                believe(p, listOf("key") + if (c.key != null) listOf(c.predicate) else c.columns)
                "${r}input(\"$p\", emptyMap<String, ${c.name}>())"
            }
            3 -> { believe(p, listOf("value")); "${r}input(\"$p\", emptyList<${pick(listOf("String", "Int", "Color"))}>())" }
            4 -> cls().let { c -> believeClass(c.predicate, c); "${r}input(emptyList<${c.name}>())" }
            5 -> cls().let { c -> believeClass(p, c); "${r}output<${c.name}>(\"$p\")" }
            8 -> when (random.nextInt(3)) {
                // A source: its columns, if any, are read when the module is solved; an extension like fromTable.
                0 -> "${r}source(\"$p\") { emptyList() }"
                1 -> { believe(p, listOf("a", "b")); "${r}source(\"$p\", listOf(\"a\", \"b\")) { emptyList() }" }
                else -> { believe(p, listOf("x")); "${r}addSource(\"$p\")" }
            }
            6 -> when {
                // A type the plug-in does not know, or a class kasp cannot map: rarer in closed modules, where either
                // leaves every navigation root unknown.
                chance(if (closed) 0.05 else 0.25) -> "${r}input(\"$p\", emptyList<Box<Int>>())"
                chance(if (closed) 0.1 else 0.35) -> pick(listOf("${r}input(\"$p\", emptyList<F0>())", "${r}output<F1>(\"$p\")", "${r}input(\"$p\", emptyMap<String, F1>())"))
                else -> cls().let { c -> believeClass(p, c); "${r}input(\"$p\", listOf<${c.name}>())" }
            }
            // An input with an alias, a navigation root.
            9 if chance(0.5) -> cls().let { c ->
                believeClass(p, c)
                val alias = "al${aliases++}"
                roots[alias] = c
                "${r}input(\"$p\", emptyList<${c.name}>(), alias = \"$alias\")"
            }
            else -> {
                val columns = (believed[p] ?: listOf("a", "b", "c").take(random.nextInt(1, 4))).let { if (chance(0.3)) it.dropLast(1) + "zz" else it }
                believe(p, columns)
                "${r}schema(\"$p\"${columns.joinToString("") { ", \"$it\"" }})"
            }
        }
    }

    private fun term(head: Boolean, i: Int) = if (head) pick(listOf("1", "2", "a")) else "X$i"

    private fun atom(head: Boolean): String {
        val pool = believed.keys.toList() + predicates + "s"
        val p = pick(pool)
        val columns = believed[p]
        val named = columns != null && chance(0.45) || chance(0.05)
        if (named) {
            val all = columns?.takeIf { it.isNotEmpty() } ?: listOf("a", "b")
            val generated = generatedOf[p].orEmpty()
            var names = when {
                head && chance(0.6) -> all.filterIndexed { k, _ -> k !in generated }
                else -> all.filter { chance(0.5) }
            }
            if (names.isEmpty()) names = listOf(all.first())
            if (chance(0.25)) names = names + pick(listOf("zz", all.first() + "e", "agee"))
            return "$p(${names.withIndex().joinToString(", ") { (k, n) -> "$n: ${term(head, k)}" }})"
        }
        val arity = if (columns != null && chance(0.6)) columns.size else random.nextInt(0, 4)
        val minus = if (chance(0.08)) "-" else ""
        if (arity == 0) return "$minus$p"
        if (head && chance(0.1)) {
            // A pool of argument vectors, of one arity or two.
            val other = if (chance(0.5)) arity else random.nextInt(1, 4)
            return "$minus$p(${(0 until arity).joinToString(", ") { "1" }}; ${(0 until other).joinToString(", ") { "2" }})"
        }
        return "$minus$p(${(0 until arity).joinToString(", ") { term(head, it) }})"
    }

    /** A navigation atom in a body: from a believed root or another name, through steps of the classes, mostly two arguments. */
    private fun navigation(): String {
        // A class's predicate mostly; else a predicate with a schema that is not a class's (a basic value, a map, a
        // source), one that may have no schema, or one that has none.
        val plain = believed.keys.filter { it !in roots }
        val root = when (random.nextInt(10)) {
            in 0..6 -> if (roots.isNotEmpty()) pick(roots.keys.toList()) else pick(predicates)
            7 -> if (plain.isNotEmpty()) pick(plain) else "zz"
            8 -> "zz"
            else -> pick(predicates)
        }
        val steps = classes.infos.flatMap { it!!.steps }.distinct() + "zz"
        val info = roots[root]
        val own = info?.steps.orEmpty()
        // Some paths from an entity root aim at an outcome that random paths reach rarely: a basic property with
        // another arity than the key and the value, a step past it, a transient property, a step the class does not
        // have. kasp decides what they are.
        val basic = own.filter { info != null && it in info.columns }
        val key = info?.key?.size
        val aim = if (key != null) random.nextInt(8) else 7
        val (path, arity) = when {
            aim == 0 && basic.isNotEmpty() -> listOf(root, pick(basic)) to key!! + pick(listOf(0, 2))
            aim == 1 && basic.isNotEmpty() -> listOf(root, pick(basic), pick(own + "zz")) to key!! + 1
            aim == 2 && "x9" in own -> listOf(root, "x9") to key!! + 1
            aim == 3 -> listOf(root, "zz") to key!! + 1
            else -> listOf(root) + (0 until if (chance(0.7)) 1 else 2).map { k -> if (k == 0 && own.isNotEmpty() && chance(0.7)) pick(own) else pick(steps) } to
                if (chance(0.6)) 2 else random.nextInt(1, 4)
        }
        return "[${path.joinToString(".")}](${(0 until arity).joinToString(", ") { "N$it" }})"
    }

    private fun statement(): String = when (random.nextInt(if (roots.isEmpty()) 8 else if (closed) 14 else 11)) {
        8, 10, 11, 12, 13 -> "h :- ${navigation()}."
        9 -> ":- ${navigation()}, ${atom(false)}."
        0, 1 -> "${atom(true)}."
        2, 3 -> ":- ${atom(false)}."
        4 -> "{ ${atom(true)} }."
        5 -> "h :- ${atom(false)}."
        6 -> "#show ${pick(believed.keys.toList() + predicates)}/${random.nextInt(0, 4)}."
        else -> "#const n = 2. ${atom(true)}."
    }

    /** A text, added through [receiver] ("" for the lambda's own `+`). */
    private fun text(receiver: String): String {
        val body = (0 until random.nextInt(1, 4)).joinToString(" ") { statement() } + if (closed && chance(0.5)) " h :- ${navigation()}." else ""
        return when {
            receiver.isEmpty() -> pick(listOf("+\"$body\"", "rules(\"$body\")"))
            receiver == "this" -> pick(listOf("+\"$body\"", "this.rules(\"$body\")"))
            else -> pick(listOf("$receiver += \"$body\"", "$receiver.rules(\"$body\")"))
        }
    }

    private fun helper(): String {
        val name = "helper${index}_${helpers.size}"
        val body = (0 until random.nextInt(0, 3)).joinToString("\n") { "    ${hit()}${if (chance(0.3)) text("m") else declaration("m")}" }
        helpers += "fun $name(m: AspModule) {\n$body\n}"
        return name
    }

    /** One statement of the module's block; [self] is how the block names the module, [leave] how it returns early. */
    private fun line(self: String, implicit: Boolean, leave: String, depth: Int = 0): String {
        val receiver = if (implicit && chance(0.75)) "" else self
        val alias = if (implicit) "this" else self
        val choice = random.nextInt(if (depth > 0 || plain) 4 else 14).let { if (noEscapes && it in 8..11) 0 else it }
        return when (choice) {
            0, 1 -> hit() + declaration(receiver)
            2, 3 -> hit() + text(if (implicit && receiver.isEmpty()) "" else alias)
            4, 5 -> hit() + declaration(receiver)
            6 -> "if (${pick(listOf("f0", "f1", "!f0"))}) { ${line(self, implicit, leave, depth + 1)} }"
            7 -> "if (${pick(listOf("f0", "f1"))}) $leave"
            8 -> "${helper()}(${if (implicit) "this" else self})"
            9 -> "run { ${line(self, implicit, leave, depth + 1)} }"
            10 -> "listOf(1).forEach { ${line(self, implicit, leave, depth + 1)} }"
            // An alias, which the plug-in does not follow.
            11 -> "val a${hits} = ${if (implicit) "this" else self}; ${hit()}${declaration("a${hits - 1}")}"
            12 -> "if (${pick(listOf("f0", "f1"))}) { ${line(self, implicit, leave, depth + 1)} } else { ${line(self, implicit, leave, depth + 1)} }"
            else -> hit() + text(if (implicit && receiver.isEmpty()) "" else alias)
        }
    }

    private fun block(self: String, implicit: Boolean, leave: String, indent: String): String =
        (0 until random.nextInt(1, 7)).joinToString("\n") { "$indent${line(self, implicit, leave)}" }

    /** What the function returning the module does with it: nothing, or more declarations and text. */
    private fun caller(): String = when (if (plain || session || closed) 4 else random.nextInt(5)) {
        0 -> ".also { ${hit()}${declaration("it")} }"
        1 -> ".also { ${hit()}${text("it")} }"
        else -> ""
    }

    /** A call chained on the result of `aspModule { }`: a text or a declaration that returns the module. */
    private fun chained(): String {
        if (chance(0.4)) return ".rules(\"${(0 until random.nextInt(1, 3)).joinToString(" ") { statement() }}\")"
        repeat(20) {
            val d = declaration("")
            if (d.startsWith("input") || d.startsWith("schema") || d.startsWith("source(")) return ".$d"
        }
        return ".constant(\"k\", 1)"
    }

    private fun held(): String = if (heldChain) (0 until random.nextInt(1, 3)).joinToString("") { chained() } else ""

    val kotlin: String = run {
        // A closed case solves its module in place, records the error, if any, and returns an empty module.
        fun solved(body: String) = "fun case$index(f0: Boolean, f1: Boolean): AspModule {\n    Trace.error = either {\n$body\n    }.leftOrNull()\n    return AspModule()\n}"
        val function = if (closed) when (holder) {
            Holder.LAMBDA -> solved("        aspModule {\n${block("this", true, "return@aspModule", "            ")}\n        }.solve().firstOrNull()")
            Holder.CHAIN -> solved(
                "        aspModule {\n${block("this", true, "return@aspModule", "            ")}\n        }" +
                    (0 until random.nextInt(1, 3)).joinToString("") { chained() } + ".solve().firstOrNull()",
            )
            Holder.VAL -> solved("        val mod = AspModule()${held()}\n${block("mod", false, "Unit", "        ")}\n        val answers = mod.solve()\n        answers.firstOrNull()")
            else -> solved(
                "        val mod = aspModule {\n${block("this", true, "return@aspModule", "            ")}\n        }${held()}\n" +
                    "${block("mod", false, "Unit", "        ")}\n        val answers = mod.solve()\n        answers.firstOrNull()",
            )
        } else when (holder) {
            Holder.LAMBDA -> "fun case$index(f0: Boolean, f1: Boolean): AspModule = aspModule {\n${block("this", true, "return@aspModule", "    ")}\n}"
            Holder.CHAIN -> "fun case$index(f0: Boolean, f1: Boolean): AspModule = aspModule {\n${block("this", true, "return@aspModule", "    ")}\n}" +
                (0 until random.nextInt(1, 3)).joinToString("") { chained() }
            Holder.VAL -> "fun case$index(f0: Boolean, f1: Boolean): AspModule {\n    val mod = AspModule()${held()}\n${block("mod", false, "return mod", "    ")}\n    return mod\n}"
            Holder.LAMBDA_IN_VAL -> "fun case$index(f0: Boolean, f1: Boolean): AspModule {\n    val mod = aspModule {\n" +
                "${block("this", true, "return@aspModule", "        ")}\n    }${held()}\n${block("mod", false, "return mod", "    ")}\n    return mod\n}"
            // The increments run in the session; the error of the session, if any, is recorded, and an empty module returned.
            Holder.SESSION, Holder.KASP_SESSION -> {
                val base = if (holder == Holder.SESSION) "    val base = aspModule {\n${block("this", true, "return@aspModule", "        ")}\n    }\n" else ""
                val opened = if (holder == Holder.SESSION) "base.session()" else "Kasp.session(\"${statement()}\")"
                val adds = (0 until random.nextInt(1, 3)).joinToString("\n") { k ->
                    val add = "s.add {\n${block("this", true, "return@add", "            ")}\n        }"
                    "        " + if (k > 0 && chance(0.5)) "if (f1) $add" else add
                }
                "fun case$index(f0: Boolean, f1: Boolean): AspModule {\n$base    Trace.error = either {\n        val s = $opened\n$adds\n    }.leftOrNull()\n    return AspModule()\n}"
            }
        }
        val run = "fun run$index(f0: Boolean, f1: Boolean): AspModule = case$index(f0, f1)${caller()}"
        listOf(
            "package schemas", "import arrow.core.raise.either\nimport io.kasp.AspModule\nimport io.kasp.Kasp\nimport io.kasp.aspModule", function, run, *helpers.toTypedArray(),
        ).joinToString("\n\n")
    }
}
