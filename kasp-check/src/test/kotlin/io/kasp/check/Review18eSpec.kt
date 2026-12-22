package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.SolveOptions
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.collections.shouldNotBeEmpty
import java.io.File
import java.net.URLClassLoader
import java.nio.file.Files

/**
 * Second independent review of #18, stage 2 (a4754bc): probes for false errors. Each snippet's `run(c)` either returns
 * a module, which kasp then solves, or solves the module where it is made (a closed scope) and returns whether kasp
 * accepted it. It is compiled with the plug-in (findings as warnings, so that the classes are written) and run for both
 * values of `c`: a finding on a module that kasp accepts for some `c` is a false error.
 *
 * A probe marks with `// hidden` the lines that declare what the plug-in must see or treat as unknown; without them the
 * same snippet must give a finding, which shows that the probe reaches the check it is about. All of these passed on
 * a4754bc (no false error found); they are kept as guards.
 */
class Review18eSpec : FunSpec({
    val shared = """
        package r18e

        import io.kasp.mapping.AspColumn
        import io.kasp.mapping.AspPredicate

        data class A(val x: Int)
        data class B(val x: Int, val y: Int)
        data class Y(val y: Int)

        typealias Col = AspColumn
        typealias Pred = AspPredicate

        data class N(@Col("n") val x: Int)

        @Pred("pn")
        data class P(val x: Int)
    """.trimIndent()
    val header = "package snippet\n\nimport arrow.core.raise.either\nimport io.kasp.*\nimport r18e.*\n\n"
    val ignored = setOf("KASP_INCOMPLETE", "KASP_CHECK_FAILED")

    /** The findings of [snippet] that kasp does not confirm: kasp accepts the module for some value of `c`. */
    fun falseErrors(snippet: String): List<String> {
        val dir = Files.createTempDirectory("r18e").toFile()
        try {
            val out = File(dir, "out")
            val diagnostics = Compiler.compile(
                mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
                listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"),
                output = out,
            )
            diagnostics.filter { it.isError }.map { it.toString() }.shouldBeEmpty()
            val findings = diagnostics.filter { it.name != null && it.name !in ignored }
            val loader = URLClassLoader(arrayOf(out.toURI().toURL()), Review18eSpec::class.java.classLoader)
            val run = loader.loadClass("snippet.SnippetKt").getMethod("run", Boolean::class.java)
            val accepted = listOf(false, true).filter { c ->
                when (val result = run.invoke(null, c)) {
                    is AspModule -> either { result.solve(SolveOptions(models = 1)).firstOrNull() }.isRight()
                    else -> result as Boolean
                }
            }
            return if (accepted.isEmpty()) emptyList() else findings.map { "$it (kasp accepts with c = $accepted)" }
        } finally {
            dir.deleteRecursively()
        }
    }

    /** The names of the findings of [snippet]. */
    fun findings(snippet: String): List<String> = Compiler.compile(
        mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
        listOf("-P", "plugin:io.kasp.check:severity=warning"),
    ).mapNotNull { it.name }.filter { it !in ignored }

    /** No false error in [snippet]; and without its `// hidden` lines, if any, a finding. */
    fun probe(snippet: String) {
        falseErrors(snippet).shouldBeEmpty()
        if ("// hidden" in snippet) findings(snippet.lines().filterNot { "// hidden" in it }.joinToString("\n")).shouldNotBeEmpty()
    }

    /** A module made by `aspModule { [body] }` and solved where it is made, so that its scope is closed. */
    fun closed(body: String, top: String = "", chain: String = ""): String =
        "$top\n\nfun run(c: Boolean) = either {\n    aspModule {\n${body.prependIndent("        ")}\n    }$chain.solve(SolveOptions(models = 1))\n}.isRight()\n"

    /** A module held by `val m = AspModule()`, with [body], and solved in the same block: a closed scope. */
    fun closedVal(body: String, top: String = ""): String =
        "$top\n\nfun run(c: Boolean) = either {\n    val m = AspModule()\n${body.prependIndent("    ")}\n    m.solve(SolveOptions(models = 1))\n}.isRight()\n"

    // ---------------------------------------------------------------------------------------------
    // Controls: the forms the probes use are analysed.
    // ---------------------------------------------------------------------------------------------

    test("control: aspModule { } returned from run is an open scope (no KASP_SCHEMA), solved in place it is closed") {
        findings("fun run(c: Boolean) = aspModule {\n    +\"q(Y) :- p(y: Y).\"\n}\n").shouldBeEmpty()
        findings(closed("+\"q(Y) :- p(y: Y).\"")).shouldContain("KASP_SCHEMA")
        findings(closedVal("m += \"q(Y) :- p(y: Y).\"")).shouldContain("KASP_SCHEMA")
    }

    test("control: a val holding AspModule() in the body of a lambda and in an init block are scopes") {
        findings("fun run(c: Boolean) = either { run { val m = AspModule(); m += \"q(Y) :- p(y: Y).\"; m.solve() } }.isRight()\n")
            .shouldContain("KASP_SCHEMA")
        findings("class H { init { val m = AspModule(); m += \"q(Y) :- p(y: Y).\" } }\nfun run(c: Boolean) = true\n")
            .shouldContain("KASP_SCHEMA")
    }

    // ---------------------------------------------------------------------------------------------
    // Context parameters: the module reaches a function as an implicit context argument.
    // ---------------------------------------------------------------------------------------------

    test("a context parameter gets the module implicitly and declares a schema") {
        probe(
            closed(
                """
                +"q(Y) :- p(y: Y)."
                addSchema() // hidden
                """.trimIndent(),
                top = """context(m: AspModule) fun addSchema() { m.schema("p", "y") }""",
            ),
        )
    }

    test("a context parameter gets the module implicitly and adds the first input") {
        probe(
            closed(
                """
                addY() // hidden
                input("p", listOf(A(1)))
                +"q(Y) :- p(y: Y)."
                """.trimIndent(),
                top = """context(m: AspModule) fun addY() { m.input("p", listOf(Y(1))) }""",
            ),
        )
    }

    test("a context parameter adds an output") {
        probe(
            closed(
                """
                out() // hidden
                +"q(Y) :- p(y: Y)."
                """.trimIndent(),
                top = """context(m: AspModule) fun out() { m.output<Y>("p") }""",
            ),
        )
    }

    test("a context parameter replaces a declared schema") {
        probe(
            closed(
                """
                schema("p", "x")
                replace() // hidden
                +"q(Y) :- p(y: Y)."
                """.trimIndent(),
                top = """context(m: AspModule) fun replace() { m.schema("p", "y") }""",
            ),
        )
    }

    test("a context parameter adds an input that wins over the output") {
        probe(
            closed(
                """
                output<A>("p")
                addY() // hidden
                +"q(Y) :- p(y: Y)."
                """.trimIndent(),
                top = """context(m: AspModule) fun addY() { m.input("p", listOf(Y(1))) }""",
            ),
        )
    }

    test("a context parameter adds an open text that the closed scope's next text continues") {
        // Stage 1 switches off every text of the compilation after an open text; stage 2 keeps checking the texts
        // of a closed scope. "r(Y)." continues "q(X) :- s(X), ", and alone it is an unsafe fact.
        probe(
            closed(
                """
                +"s(1)."
                begin() // hidden
                +"r(Y)."
                """.trimIndent(),
                top = """context(m: AspModule) fun begin() { m += "q(X) :- s(X), " }""",
            ),
        )
    }

    test("a context-parameter property read in the lambda") {
        probe(
            closed(
                """
                +"q(Y) :- p(y: Y)."
                check(declared) // hidden
                """.trimIndent(),
                top = """context(m: AspModule) val declared: Boolean get() { m.schema("p", "y"); return true }""",
            ),
        )
    }

    test("a value of a function type with a context parameter, invoked in the lambda") {
        probe(
            closed(
                """
                +"q(Y) :- p(y: Y)."
                f() // hidden
                """.trimIndent(),
                top = """val f: context(AspModule) () -> Unit = { contextOf<AspModule>().schema("p", "y") }""",
            ),
        )
    }

    test("the stdlib context(...) function given this") {
        probe(
            closed(
                """
                +"q(Y) :- p(y: Y)."
                context(this) { addSchema() } // hidden
                """.trimIndent(),
                top = """context(m: AspModule) fun addSchema() { m.schema("p", "y") }""",
            ),
        )
    }

    // ---------------------------------------------------------------------------------------------
    // Other implicit or indirect uses of the module.
    // ---------------------------------------------------------------------------------------------

    test("a bound callable reference with this") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval f = this::schema // hidden\nf(\"p\", arrayOf(\"y\")) // hidden"))
    }

    test("a callable reference to a member of the implicit receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval f = ::schema // hidden\nf(\"p\", arrayOf(\"y\")) // hidden"))
    }

    test("apply on the implicit receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\napply { schema(\"p\", \"y\") } // hidden"))
    }

    test("also on the implicit receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nalso { it.schema(\"p\", \"y\") } // hidden"))
    }

    test("an extension function called on the implicit receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\naddSchema() // hidden", top = "fun AspModule.addSchema() { schema(\"p\", \"y\") }"))
    }

    test("an extension property read on the implicit receiver, as a val and as a statement") {
        val top = "val AspModule.declared: Boolean get() { schema(\"p\", \"y\"); return true }"
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval d = declared // hidden\ncheck(d) // hidden", top = top))
        probe(closed("+\"q(Y) :- p(y: Y).\"\ndeclared // hidden", top = top))
    }

    test("a member extension of another class, called inside with(...)") {
        probe(
            closed(
                "+\"q(Y) :- p(y: Y).\"\nwith(Helper()) { addSchema() } // hidden",
                top = "class Helper { fun AspModule.addSchema() { schema(\"p\", \"y\") } }",
            ),
        )
    }

    test("a value of extension function type invoked on the implicit receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval f: AspModule.() -> Unit = { schema(\"p\", \"y\") }\nf() // hidden"))
    }

    test("a local function that captures the receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nfun helper() { schema(\"p\", \"y\") } // hidden\nhelper() // hidden"))
    }

    test("a local class that captures the receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nclass H { fun go() { schema(\"p\", \"y\") } } // hidden\nH().go() // hidden"))
    }

    test("an anonymous object that captures the receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval o = object { fun go() { schema(\"p\", \"y\") } } // hidden\no.go() // hidden"))
    }

    test("a lazy local val that captures the receiver") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nval d by lazy { schema(\"p\", \"y\") } // hidden\nd.hashCode() // hidden"))
    }

    test("a nested aspModule that uses the outer module by its label") {
        probe(
            """
            fun run(c: Boolean) = either {
                aspModule outer@{
                    +"q(Y) :- p(y: Y)."
                    aspModule { this@outer.schema("p", "y") } // hidden
                }.solve(SolveOptions(models = 1))
            }.isRight()
            """.trimIndent(),
        )
    }

    test("a string template that declares a schema runs before the text is added") {
        probe(closed("+\"q(Y) :- p(y: Y). % ${'$'}{schema(\"p\", \"y\").name}\""))
        findings(closed("+\"q(Y) :- p(y: Y). % ${'$'}{name}\"")).shouldBeEmpty() // the hole reads the module: an escape
        findings(closed("+\"q(Y) :- p(y: Y). % ${'$'}{c}\"")).shouldContain("KASP_SCHEMA")
    }

    test("an argument of the text call that passes the module on") {
        probe(closed("rules(withSchema(this))", top = "fun withSchema(m: AspModule): String { m.schema(\"p\", \"y\"); return \"q(Y) :- p(y: Y).\" }"))
    }

    test("a pushDown assignment whose value declares a schema") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\npushDown = run { schema(\"p\", \"y\"); false } // hidden"))
    }

    test("a val holding AspModule() used inside a nested aspModule") {
        probe(closedVal("m += \"q(Y) :- p(y: Y).\"\naspModule { with(m) { schema(\"p\", \"y\") } } // hidden"))
    }

    test("an extension function adds an open text: the closed-looking scope is not closed") {
        probe(closed("+\"s(1).\"\nbegin() // hidden\n+\"r(Y).\"", top = "fun AspModule.begin() { this += \"q(X) :- s(X), \" }"))
    }

    // ---------------------------------------------------------------------------------------------
    // Control flow and the order of events.
    // ---------------------------------------------------------------------------------------------

    test("a schema chained on the result of the lambda after the text") {
        probe(closed("+\"q(Y) :- p(y: Y).\"", chain = "\n    .schema(\"p\", \"y\") // hidden\n    "))
    }

    test("a return out of aspModule from an inline lambda before an input in the lambda") {
        probe(
            """
            fun run(c: Boolean): AspModule {
                val m = aspModule {
                    listOf(1).forEach { if (c) return@aspModule } // hidden
                    input("p", listOf(A(1)))
                }
                m.input("p", listOf(Y(1)))
                m += "q(Y) :- p(y: Y)."
                return m
            }
            """.trimIndent(),
        )
    }

    test("an elvis return in an argument skips the input") {
        val snippet = { argument: String ->
            """
            fun run(c: Boolean): AspModule {
                val m = aspModule {
                    input("p", $argument)
                }
                m.input("p", listOf(Y(1)))
                m += "q(Y) :- p(y: Y)."
                return m
            }
            """.trimIndent()
        }
        probe(snippet("(if (c) null else listOf(A(1))) ?: return@aspModule"))
        findings(snippet("listOf(A(1))")).shouldContain("KASP_COLUMN")
    }

    test("an input in a while loop before the first certain input (a for loop that uses the module is an escape: no check)") {
        probe(
            closed(
                """
                var i = 0
                while (i < 1) {
                    input("p", listOf(Y(1))) // hidden
                    +"q(Y) :- p(y: Y)."
                    i++
                }
                input("p", listOf(A(1)))
                """.trimIndent(),
            ),
        )
    }

    test("a text in a while loop and the schema after the loop") {
        probe(closedVal("var i = 0\nwhile (i < 1) {\n    m += \"q(Y) :- p(y: Y).\"\n    i++\n}\nm.schema(\"p\", \"y\") // hidden"))
    }

    test("an if-else that declares the schema in both branches") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nif (c) schema(\"p\", \"y\") // hidden\nelse schema(\"p\", \"y\") // hidden"))
    }

    test("a try whose catch declares the schema") {
        probe(
            closed(
                """
                +"q(Y) :- p(y: Y)."
                try { if (c) error("x") } catch (e: IllegalStateException) { schema("p", "y") } // hidden
                if (!c) schema("p", "y") // hidden
                """.trimIndent(),
            ),
        )
    }

    test("a when with the module as subject") {
        probe(closed("+\"q(Y) :- p(y: Y).\"\nwhen (this) { is AspModule -> schema(\"p\", \"y\") } // hidden"))
    }

    test("a val holding AspModule() in the body of a lambda whose value is the module") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule = run {
                val m = AspModule()
                m += "q(Y) :- p(y: Y)."
                m.constant("k", 1)
            }.schema("p", "y")
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val holding AspModule() in an if branch whose value is the module") {
        falseErrors(
            """
            fun run(c: Boolean): AspModule {
                val x = if (c || !c) {
                    val m = AspModule()
                    m += "q(Y) :- p(y: Y)."
                    m.constant("k", 1)
                } else AspModule()
                return x.schema("p", "y")
            }
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    test("a val holding AspModule() in an init block of a class that keeps the module") {
        falseErrors(
            """
            class Holder {
                var kept: AspModule? = null
                init {
                    val m = AspModule()
                    m += "q(Y) :- p(y: Y)."
                    if (true) { kept = m.constant("k", 1) }
                }
            }

            fun run(c: Boolean): AspModule = Holder().kept!!.schema("p", "y")
            """.trimIndent(),
        ).shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // Mapping.
    // ---------------------------------------------------------------------------------------------

    test("@AspColumn through a typealias") {
        probe(closed("input(\"p\", listOf(N(1)))\n+\"q(X) :- p(n: X).\""))
        findings(closed("input(\"p\", listOf(N(1)))\n+\"q(X) :- p(x: X).\"")).shouldContain("KASP_COLUMN")
    }

    test("@AspPredicate through a typealias, with input(values) and with output(relation())") {
        probe(closed("input(listOf(P(1)))\n+\"q(X) :- pn(x: X).\""))
        findings(closed("input(listOf(P(1)))\n+\"q(X) :- pn(z: X).\"")).shouldContain("KASP_COLUMN")
        probe(closed("output(relation<P>())\n+\"pn(x: 1).\""))
        findings(closed("output(relation<P>())\n+\"pn(z: 1).\"")).shouldContain("KASP_COLUMN")
    }

    test("an input of an array and of nested lists") {
        probe(closed("input(\"p\", arrayOf(Y(1)))\n+\"q(Y) :- p(y: Y).\""))
        findings(closed("input(\"p\", arrayOf(Y(1)))\n+\"q(Y) :- p(z: Y).\"")).shouldContain("KASP_COLUMN")
        probe(closed("input(\"p\", listOf(listOf(Y(1))))\n+\"q(Y) :- p(y: Y).\""))
        findings(closed("input(\"p\", listOf(listOf(Y(1))))\n+\"q(Y) :- p(z: Y).\"")).shouldContain("KASP_COLUMN")
    }
})
