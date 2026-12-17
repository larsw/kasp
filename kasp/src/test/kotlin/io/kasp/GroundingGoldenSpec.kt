package io.kasp

import io.kasp.cli.Command
import io.kasp.cli.run
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.io.ByteArrayOutputStream
import java.io.PrintStream

/**
 * The ground programs that `kasp --ground` prints must not change when the grounder is optimized.
 * Each program in `src/test/resources/grounding/<set>.cases` is grounded and its output (or error
 * message) compared with `<set>.golden`, recorded with an earlier grounder.
 */
internal class GroundingGoldenSpec : FunSpec({

    /** The sections of a resource file: the text after each `### name` line, by name. */
    fun sections(resource: String): Map<String, String> {
        val text = checkNotNull(GroundingGoldenSpec::class.java.getResource(resource)) { "missing $resource" }.readText()
        return text.split(Regex("^### ", RegexOption.MULTILINE)).drop(1).associate { section ->
            section.substringBefore('\n') to section.substringAfter('\n').trimEnd()
        }
    }

    fun ground(program: String): String {
        val out = ByteArrayOutputStream()
        val err = ByteArrayOutputStream()
        val status = run(Command(ground = true), PrintStream(out, true), PrintStream(err, true)) { program }
        return (if (status == 0) out else err).toString().trimEnd()
    }

    for (set in listOf("bench", "edge", "spec", "random", "language")) {
        val programs = sections("/grounding/$set.cases")
        val golden = sections("/grounding/$set.golden")
        test("$set: every program has a recorded ground program") {
            programs.keys shouldBe golden.keys
        }
        context(set) {
            for ((name, program) in programs) {
                test(name) { ground(program) shouldBe golden.getValue(name) }
            }
        }
    }
})
