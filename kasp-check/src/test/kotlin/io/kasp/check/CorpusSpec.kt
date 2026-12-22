package io.kasp.check

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContainAll
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.ints.shouldBeGreaterThan
import java.io.File

/**
 * The plug-in on the programs of this repository: the tests of kasp and kasp-rdf (compiled with it), the
 * examples and the README. It reports nothing on a program that kasp accepts. The tests also hold programs
 * that kasp rejects, on purpose; each finding there is listed below, with what kasp says at run time.
 */
class CorpusSpec : FunSpec({
    val root = File(System.getProperty("kasp.root") ?: "..").canonicalFile

    /** The class path entries that hold the classes of [marker] (kasp's or kasp-rdf's): their internals are visible to their tests. */
    fun friend(marker: String): String = Compiler.classpath.first { entry ->
        val f = File(entry)
        if (f.isDirectory) File(f, marker).exists() else java.util.zip.ZipFile(f).use { it.getEntry(marker) != null }
    }

    fun sources(dir: String) = File(root, dir).walk().filter { it.isFile && it.extension == "kt" }.toList()

    fun compile(dir: String, marker: String): List<Diagnostic> {
        val files = sources(dir)
        files.size shouldBeGreaterThan 0
        val diagnostics = Compiler.compile(emptyMap(), listOf("-Xfriend-paths=${friend(marker)}", "-Xreport-all-warnings"), files = files)
        // The whole corpus was analysed: nothing but kasp-check's findings is an error.
        diagnostics.filter { it.isError && it.name == null }.shouldBeEmpty()
        return diagnostics.filter { it.name != null }
    }

    /** Each finding as its file, diagnostic and the line of source it is on, which does not move when other lines do. */
    fun List<Diagnostic>.located() = map { d -> "${File(d.file).name} ${d.name}: ${File(d.file).readLines()[d.line - 1].trim()}" }

    test("the tests of kasp: findings only on the programs that kasp rejects") {
        compile("kasp/src/test/kotlin", "io/kasp/Kasp.class").located() shouldContainExactlyInAnyOrder REJECTED_BY_KASP.keys
    }

    test("the tests of kasp-rdf: no findings") {
        compile("kasp-rdf/src/test/kotlin", "io/kasp/rdf/RdfStore.class").located().shouldBeEmpty()
    }

    test("the examples: no findings, each file as the text of a module") {
        val examples = File(root, "examples").listFiles { f -> f.extension == "lp" }!!.sorted()
        examples.size shouldBeGreaterThan 20
        examples.flatMap { f -> StatementChecks.check(known(f.readText())).map { "${f.name}: $it" } }.shouldBeEmpty()
    }

    test("the README: no findings in the texts given to modules") {
        val texts = readmeTexts(File(root, "README.md").readText())
        texts.size shouldBeGreaterThan 10
        texts.flatMap { t -> StatementChecks.check(t).map { "$it in ${t.pieces}" } }.shouldBeEmpty()
    }

    test("the README's modules, compiled: no findings against their schemas, which the plug-in knows") {
        val blocks = readmeBlocks(File(root, "README.md").readText()).withIndex().filter { "input(" in it.value }
        blocks.size shouldBeGreaterThan 2
        val sources = blocks.associate { (i, block) -> "Readme$i.kt" to readmeProgram(i, block) } + ("Prelude.kt" to README_PRELUDE)
        val dump = File.createTempFile("kasp-readme", ".txt")
        try {
            System.setProperty("kasp.check.dumpSchemas", dump.path)
            val diagnostics = try {
                Compiler.compile(sources, listOf("-Xreport-all-warnings"))
            } finally {
                System.clearProperty("kasp.check.dumpSchemas")
            }
            diagnostics.filter { it.isError || it.name != null }.shouldBeEmpty()
            val known = dump.readLines().map { it.split('\t') }.filter { it[1] == "known" }.map { it[0] }.toSet()
            known shouldContainAll listOf("node", "arc", "people", "inTeam")
        } finally {
            dump.delete()
        }
    }

}) {
    companion object {
        /**
         * The findings in kasp's tests, each on a module text that kasp rejects when the module is solved, with
         * the test's own expectation. Reviewed by reading each test.
         */
        val REJECTED_BY_KASP: Map<String, String> = mapOf(
            "ModuleSpec.kt KASP_SYNTAX: val error = either { aspModule { +\"p(X :- q(X).\" }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()"
                to "ParseError: expected ')' but found ':-'",
            "ModuleSpec.kt KASP_UNSAFE_RULE: either { aspModule { +\"p(X) :- not q(X).\" }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()"
                to "UnsafeRule",
            "SessionSpec.kt KASP_SYNTAX: either { aspModule { +\"#include \\\"other.lp\\\".\" }.session() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()"
                to "ParseError: cannot include \"other.lp\"",
            // Stage 2: against the schemas of the module
            "MappingSpec.kt KASP_COLUMN: either { aspModule { input(\"person\", people); rules(\"x(N) :- person(name: N, height: H).\") }.solve() }"
                to "UnknownColumn height",
            "MappingSpec.kt KASP_ARITY: either { aspModule { input(\"person\", people); rules(\"x(N) :- person(N, A).\") }.solve() }"
                to "ArityMismatch, expected 5",
            "ModuleSpec.kt KASP_SCHEMA: either { aspModule { +\"p(X) :- q(name: X).\" }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownSchema>()"
                to "UnknownSchema",
            "ModuleSpec.kt KASP_ARITY: either { aspModule { input(\"x\", listOf(Address(\"Oslo\", 150))); input(\"x\", listOf(Human(\"ann\", Gender.F))) }.solve() }"
                to "ArityMismatch, context conflicting mappings",
            "ModuleSpec.kt KASP_COLUMN: either { aspModule { input(\"person\", listOf(Human(\"ann\", Gender.F))); +\"person(name: bob).\" }.solve() }"
                to "MappingError: column 'gender' must be given in the head atom",
            // Stage 3: navigation and mappings
            "MappingSpec.kt KASP_MAPPING: either { aspModule { input(\"tree\", listOf(Tree(\"a\", null))) }.solve() }.shouldBeLeft()"
                to "MappingError: recursive type definitions",
            "MappingSpec.kt KASP_MAPPING: either { aspModule { input(\"bag\", listOf(Bag(listOf(\"x\")))) }.solve() }.shouldBeLeft()"
                to "MappingError: collection-valued property needs @AspAssociation",
            "ModuleSpec.kt KASP_NAVIGATION: either { aspModule { input(\"company\", b, alias = \"b\"); +\"p(N) :- [b.planes](_, N).\" }.solve() }"
                to "UnknownColumn planes",
            "ModuleSpec.kt KASP_NAVIGATION: either { aspModule { input(\"company\", b, alias = \"b\"); +\"p(N) :- [b.flights](N).\" }.solve() }"
                to "ArityMismatch",
            "ModuleSpec.kt KASP_NAVIGATION: either { aspModule { input(\"emp\", listOf(Emp(1, \"Ann\")), alias = \"e\"); +\"c(E, C) :- [e.cache](E, C).\" }.solve() }"
                to "MappingError: 'cache' is transient",
        )

        /** What the README's Kotlin blocks use without declaring it. */
        private val README_PRELUDE = """
            package readme

            import io.kasp.AspModule

            data class Person(val name: String, val gender: String)
            data class Membership(val name: String, val gender: String)
            val nodes = listOf("a", "b")
            val arcs = listOf(Arc("a", "b"))
            val people = listOf(Person("ann", "f"))
            val forceMixedGenders = true
            val dyn = AspModule()
            val module = AspModule()
            fun use(value: Any?) = Unit
        """.trimIndent()

        private fun readmeBlocks(readme: String): List<String> =
            Regex("```kotlin\\n(.*?)```", RegexOption.DOT_MATCHES_ALL).findAll(readme).map { it.groupValues[1] }.toList()

        /** A README block as a Kotlin file: its classes at the top level, the rest in a function. */
        private fun readmeProgram(index: Int, block: String): String {
            val (classes, statements) = block.lines().partition { it.startsWith("data class ") }
            return listOf(
                "package readme",
                "import arrow.core.Option",
                "import io.kasp.*",
                classes.joinToString("\n"),
                "fun block$index() {\n${statements.joinToString("\n")}\n}",
            ).joinToString("\n\n")
        }

        internal fun known(text: String): AspText = AspText(listOf(Piece.Known.at(text, 0, 1)))

        /**
         * The texts given to modules (`+"..."`, `+= "..."`, `rules("...")`) in the Kotlin blocks of the README,
         * with templates as holes that are not known.
         */
        internal fun readmeTexts(readme: String): List<AspText> {
            val blocks = Regex("```kotlin\\n(.*?)```", RegexOption.DOT_MATCHES_ALL).findAll(readme).map { it.groupValues[1] }
            val call = Regex("(?:\\+=?|rules\\()\\s*(\"\"\"(.*?)\"\"\"|\"((?:[^\"\\\\\\n]|\\\\.)*)\")", RegexOption.DOT_MATCHES_ALL)
            return blocks.flatMap { block ->
                call.findAll(block).map { m -> if (m.groupValues[1].startsWith("\"\"\"")) template(m.groupValues[2]) else template(unescape(m.groupValues[3])) }
            }.toList()
        }

        private fun template(text: String): AspText {
            val pieces = ArrayList<Piece>()
            var last = 0
            for (m in Regex("""\$\{[^}]*}|\$[A-Za-z_]\w*""").findAll(text)) {
                pieces += Piece.Known.at(text.substring(last, m.range.first), 0, 1)
                pieces += Piece.Hole(numeric = false, 0, 1)
                last = m.range.last + 1
            }
            pieces += Piece.Known.at(text.substring(last), 0, 1)
            return AspText(pieces)
        }

        private fun unescape(s: String): String = Regex("""\\(.)""").replace(s) { m ->
            when (val c = m.groupValues[1]) {
                "n" -> "\n"
                "t" -> "\t"
                else -> c
            }
        }
    }
}
