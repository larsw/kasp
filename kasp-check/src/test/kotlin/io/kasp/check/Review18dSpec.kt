package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.SolveOptions
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldNotBeEmpty
import java.io.File
import java.net.URLClassLoader
import java.nio.file.Files

/**
 * Review of #18, stage 2 (a5bed9b): each test was a defect (false errors from offsets taken as the order of events,
 * from `val`s that hold the module indirectly, from `if` and `try` aliases, and `AspModule()` scopes that were never
 * analysed), kept as a regression test. Each snippet is compiled with
 * the plug-in (findings as warnings, so that the classes are written), its `run(c)` builds the module for both values
 * of `c`, and kasp solves it: a stage-2 finding (or any error finding) on a module that kasp accepts for some `c` is a
 * false error.
 */
class Review18dSpec : FunSpec({
    val shared = """
        package r18d

        data class A(val x: Int)
        data class B(val x: Int, val y: Int)
        data class Y(val y: Int)
        data class Person(val name: String, val age: Int)
    """.trimIndent()
    val header = "package snippet\n\nimport io.kasp.*\nimport r18d.*\n\n"

    /** The error findings of [snippet] that kasp does not confirm: kasp accepts the module for some value of `c`. */
    fun falseErrors(snippet: String): List<String> {
        val dir = Files.createTempDirectory("r18d").toFile()
        try {
            val out = File(dir, "out")
            val diagnostics = Compiler.compile(
                mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
                listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"),
                output = out,
            )
            diagnostics.filter { it.isError }.map { it.toString() }.shouldBeEmpty()
            val findings = diagnostics.filter { it.name != null && it.name != "KASP_INCOMPLETE" && it.name != "KASP_CHECK_FAILED" }
            val loader = URLClassLoader(arrayOf(out.toURI().toURL()), Review18dSpec::class.java.classLoader)
            val run = loader.loadClass("snippet.SnippetKt").getMethod("run", Boolean::class.java)
            val accepted = listOf(false, true).filter { c ->
                val module = run.invoke(null, c) as AspModule
                either { module.solve(SolveOptions(models = 1)).firstOrNull() }.isRight()
            }
            return if (accepted.isEmpty()) emptyList() else findings.map { "$it (kasp accepts with c = $accepted)" }
        } finally {
            dir.deleteRecursively()
        }
    }

    // ---------------------------------------------------------------------------------------------
    // Calls chained on the module share their start offset, and an inner call is not "before" the outer one.
    // ---------------------------------------------------------------------------------------------

    test("a source chained before an input registers the predicate first (chained calls share their start offset)") {
        // The source gives p the columns (y); the input of A, (x), comes second with the same arity and does not win.
        falseErrors(
            """
            fun run(c: Boolean) = aspModule {
                source("p", listOf("y")) { emptyList() }.input("p", listOf(A(1)))
                +"q(Y) :- p(y: Y)."
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a declaration in the arguments of an input runs before the input (source offsets are not the order)") {
        falseErrors(
            """
            fun run(c: Boolean) = aspModule {
                input("p", listOf(A(1)).also { source("p", listOf("y")) { emptyList() } })
                +"q(Y) :- p(y: Y)."
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("the module passed on in the arguments of an input escapes before the input") {
        falseErrors(
            """
            fun load(m: AspModule): List<A> {
                m.source("p", listOf("y")) { emptyList() }
                return listOf(A(1))
            }

            fun run(c: Boolean) = aspModule {
                input("p", load(this))
                +"q(Y) :- p(y: Y)."
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // A local val that holds the module, but not as the initializer itself: its uses are not seen.
    // ---------------------------------------------------------------------------------------------

    test("a val holding aspModule { }.constant(...) is still followed: an input added through it wins over the output") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = aspModule {
                    output<A>("p")
                    +"q(Y) :- p(y: Y)."
                }.constant("c", 1)
                m.input("p", listOf(Y(1)))
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val holding aspModule { }.constant(...) does not start a new scope: the input in the lambda wins") {
        // Found after the review: the val's uses were read as a module of their own, without the lambda's input of Y.
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = aspModule {
                    input("p", listOf(Y(1)))
                }.constant("c", 1)
                m.input("p", listOf(A(1)))
                m += "q(Y) :- p(y: Y)."
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val holding AspModule().input(...) does not start a new scope: the chained input wins") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule().input("p", listOf(Y(1)))
                m.input("p", listOf(A(1)))
                m += "q(Y) :- p(y: Y)."
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val holding aspModule { }.rules(...) that is passed to a helper is not a closed scope") {
        falseErrors(
            """
            fun helper(m: AspModule) { m.input("p", listOf(Y(1))) }

            fun run(c: Boolean): AspModule {
                val m = aspModule {
                    output<A>("p")
                    +"q(Y) :- p(y: Y)."
                }.rules("")
                helper(m)
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a module held in the subject of a when gets its schema there") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule = when (val m = aspModule { +"q(Y) :- p(y: Y)." }) {
                else -> { m.schema("p", "y"); m }
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("the stage-1 rule for open texts is not softened for a module whose later uses are not seen") {
        // `r(X).` continues the open text `q(X) :- s(X), ` added through the val after the lambda: the module is safe.
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                var later: () -> Unit = {}
                val m = aspModule {
                    later = { +"r(X)." }
                }.constant("c", 1)
                m += "q(X) :- s(X), "
                later()
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // A val initialised by an if, when or try may hold another module.
    // ---------------------------------------------------------------------------------------------

    test("a val that holds this module or another one, by an if, does not give this module its declarations") {
        falseErrors(
            """
            fun run(c: Boolean) = aspModule {
                val other = if (c) this else AspModule()
                other.input("p", listOf(A(1)))
                +"p(1,2)."
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val that holds this module or another one, by a try, does not conflict with this module's inputs") {
        falseErrors(
            """
            fun run(c: Boolean) = aspModule {
                val other = try { if (c) this else error("no") } catch (e: IllegalStateException) { AspModule() }
                other.input("p", listOf(A(1)))
                input("p", listOf(B(1, 2)))
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // Scopes that start at AspModule() are never analysed (the constructor's callable name is the class name, not
    // <init>): the README's "a local val that holds a module" does not hold for them, and SchemaDifferentialSpec's
    // VAL holder is not checked against schemas at all.
    // ---------------------------------------------------------------------------------------------

    test("a val holding AspModule() is a module scope, as the README and the design notes say") {
        val dir = Files.createTempDirectory("r18d").toFile()
        try {
            val diagnostics = Compiler.compile(
                mapOf(
                    "Shared.kt" to shared,
                    "Snippet.kt" to header + "fun run(): AspModule {\n    val m = AspModule()\n    m.input(\"p\", listOf(A(1)))\n    m += \"p(1,2).\"\n    return m\n}\n",
                ),
            )
            diagnostics.filter { it.name == "KASP_ARITY" }.shouldNotBeEmpty()
        } finally {
            dir.deleteRecursively()
        }
    }

    // Guards: these pass now only because AspModule() scopes are not analysed. With the constructor recognised (tried
    // locally by also accepting the callable name "AspModule"), each of them gives a false error.

    test("guard: AspModule().rules(...) in a val, with a schema declared through the val") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule().rules("q(Y) :- p(y: Y).")
                m.schema("p", "y")
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("guard: AspModule().rules(...) in a val, with the input added through the val") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule().rules("adult(N) :- person(name: N, age: A), A >= 18.")
                m.input("person", listOf(Person("ann", 30)))
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("guard: a source chained before an input on a val holding AspModule()") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule()
                m.source("p", listOf("y")) { emptyList() }.input("p", listOf(A(1)))
                m += "q(Y) :- p(y: Y)."
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("guard: a val that holds the module or another one, by an if, on a val holding AspModule()") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule()
                val x = if (c) m else AspModule()
                x.input("p", listOf(A(1)))
                m.input("p", listOf(B(1, 2)))
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("guard: a val that holds the module or another one, by try/finally, on a val holding AspModule()") {
        // The value of try/finally is that of the try block; the finally block's last expression is dropped.
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val m = AspModule()
                val x = try { AspModule() } finally { m }
                x.input("p", listOf(A(1)))
                m += "p(1,2)."
                return m
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }
})
