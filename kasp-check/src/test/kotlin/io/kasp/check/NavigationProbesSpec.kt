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
 * Probes for false errors of stage 3 (navigation, mapping errors, session increments), kept as guards. Each snippet's
 * `run(c)` either returns a module, which kasp then solves, or solves the module where it is made (a closed scope)
 * and returns whether kasp accepted it. It is compiled with the plug-in (findings as warnings, so that the classes are
 * written) and run for both values of `c`: a finding on a module that kasp accepts for some `c` is a false error.
 *
 * A probe marks with `// hidden` the lines that declare what the plug-in must see or treat as unknown; without them the
 * same snippet must give a finding, which shows that the probe reaches the check it is about.
 */
class NavigationProbesSpec : FunSpec({
    val shared = """
        package nav3

        import arrow.core.Option
        import arrow.core.Some
        import io.kasp.mapping.AspAssociation
        import io.kasp.mapping.AspId
        import io.kasp.mapping.AspTransient
        import io.kasp.mapping.TermCodec
        import io.kasp.syntax.Term
        import jakarta.persistence.CollectionTable
        import jakarta.persistence.ElementCollection
        import jakarta.persistence.EmbeddedId

        data class Skill(@AspId val name: String, val level: Int)
        data class Addr(val city: String, val zip: Int)
        data class Boss(@AspId val id: Int, val title: String)
        data class Emp(
            @AspId val id: Int,
            val name: String,
            val addr: Addr?,
            @AspAssociation("hasSkill") val skills: Set<Skill>,
            val boss: Boss?,
            @AspTransient val note: String = "",
        )
        data class Twin(@AspId val id: Int, val title: String, @AspAssociation val tags: Set<String>)
        abstract class Animal { abstract val name: String }
        data class Dog(@AspId override val name: String, val barks: Boolean) : Animal()
        data class Kennel(@AspId val id: Int, @AspAssociation val dogs: List<Dog>)
        open class Named(open val name: String)
        class Cat(name: String, @AspId val id: Int) : Named(name)
        class Tagged<T>(@AspId val id: Int, val tag: String)
        data class Rated(@AspId val id: Int, @AspAssociation val rates: Map<Skill, Int>, @ElementCollection @CollectionTable(name = "badge") val badges: Set<String>)
        data class Group(@AspId val id: Int, @AspAssociation val homes: List<Addr>)
        typealias Assoc = AspAssociation
        data class Person(@AspId val id: Int, @Assoc("knows") val friends: Set<Person>)
        data class Key(val a: Int, val b: Int)
        data class Box(@EmbeddedId val key: Key, val v: Int)
        class Bad(val a: String, b: Int)
        data class Two(val a: Int, val b: Int)

        /** Makes Two a basic value. */
        object TwoCodec : TermCodec<Two> {
            override fun encode(value: Two): Term = Term.Num((value.a * 10 + value.b).toLong())
            override fun decode(term: Term): Option<Two> = Some(Two(0, 0))
        }

        val emps = listOf(Emp(1, "ann", Addr("Oslo", 150), setOf(Skill("kotlin", 3)), Boss(7, "cto")))
        val bosses = listOf(Boss(7, "cto"))
        val twins = listOf(Twin(7, "cto", setOf("x")))
    """.trimIndent()
    val header = "package snippet\n\nimport arrow.core.raise.either\nimport io.kasp.*\nimport io.kasp.mapping.Mapper\nimport nav3.*\n\n"
    val ignored = setOf("KASP_INCOMPLETE", "KASP_CHECK_FAILED")

    /** The findings of [snippet], compiled with the plug-in, and the values of `c` for which kasp accepts the module. */
    fun outcome(snippet: String): Pair<List<Diagnostic>, List<Boolean>> {
        val dir = Files.createTempDirectory("nav3").toFile()
        try {
            val out = File(dir, "out")
            val diagnostics = Compiler.compile(
                mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
                listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"),
                output = out,
            )
            diagnostics.filter { it.isError }.map { it.toString() }.shouldBeEmpty()
            val findings = diagnostics.filter { it.name != null && it.name !in ignored }
            val loader = URLClassLoader(arrayOf(out.toURI().toURL()), NavigationProbesSpec::class.java.classLoader)
            val run = loader.loadClass("snippet.SnippetKt").getMethod("run", Boolean::class.java)
            val accepted = listOf(false, true).filter { c ->
                when (val result = run.invoke(null, c)) {
                    is AspModule -> either { result.solve(SolveOptions(models = 1)) }.isRight()
                    else -> result as Boolean
                }
            }
            return findings to accepted
        } finally {
            dir.deleteRecursively()
        }
    }

    /** The findings of [snippet] that kasp does not confirm: kasp accepts the module for some value of `c`. */
    fun falseErrors(snippet: String): List<String> {
        val (findings, accepted) = outcome(snippet)
        return if (accepted.isEmpty()) emptyList() else findings.map { "$it (kasp accepts with c = $accepted)" }
    }

    /** The names of the findings of [snippet]. */
    fun findings(snippet: String): List<String> = Compiler.compile(
        mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
        listOf("-P", "plugin:io.kasp.check:severity=warning"),
    ).mapNotNull { it.name }.filter { it !in ignored }

    /** A control: kasp rejects [snippet] for both values of `c`, and the plug-in reports [name]. */
    fun rejected(snippet: String, name: String) {
        val (findings, accepted) = outcome(snippet)
        accepted.shouldBeEmpty()
        findings.mapNotNull { it.name }.shouldContain(name)
    }

    /** No false error in [snippet]; and without its `// hidden` lines, if any, a finding. */
    fun probe(snippet: String) {
        falseErrors(snippet).shouldBeEmpty()
        if ("// hidden" in snippet) findings(snippet.lines().filterNot { "// hidden" in it }.joinToString("\n")).shouldNotBeEmpty()
    }

    /** A module made by `aspModule { [body] }` and solved where it is made, so that its scope is closed. */
    fun closed(body: String, top: String = "", mapper: String = ""): String =
        "$top\n\nfun run(c: Boolean) = either {\n    aspModule($mapper) {\n${body.prependIndent("        ")}\n    }.solve(SolveOptions(models = 1))\n}.isRight()\n"

    /** A session of a module with [base], to which [body] is added; whether kasp accepted all of it. */
    fun session(body: String, base: String = "", mapper: String = ""): String =
        "fun run(c: Boolean) = either {\n    val m = aspModule($mapper) {\n${base.prependIndent("        ")}\n    }\n    val s = m.session()\n" +
            "    s.add {\n${body.prependIndent("        ")}\n    }\n}.isRight()\n"

    // ---------------------------------------------------------------------------------------------
    // Navigation roots: inputs, aliases and the classes they register.
    // ---------------------------------------------------------------------------------------------

    test("control: a wrong step, a transient step and a wrong arity are found in a closed scope") {
        rejected(closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.title](E, T).\""), "KASP_NAVIGATION")
        rejected(closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.note](E, T).\""), "KASP_NAVIGATION")
        rejected(closed("input(\"emp\", emps)\n+\"x(E) :- [emp.skills](E).\""), "KASP_NAVIGATION")
    }

    test("a later input whose alias is the root: the path starts from its class") {
        probe(closed("input(\"emp\", emps)\ninput(\"boss\", bosses, alias = \"emp\") // hidden\n+\"x(E, T) :- [emp.title](E, T).\""))
    }

    test("an input whose alias is the root, made after the text") {
        probe(closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.title](E, T).\"\ninput(\"boss\", bosses, alias = \"emp\") // hidden"))
    }

    test("an alias in a branch") {
        probe(closed("input(\"emp\", emps)\nif (c) input(\"boss\", bosses, alias = \"emp\") // hidden\n+\"x(E, T) :- [emp.title](E, T).\""))
    }

    test("an alias that is a constant, and one that is not") {
        probe(closed("input(\"emp\", emps)\ninput(\"boss\", bosses, alias = ALIAS) // hidden\n+\"x(E, T) :- [emp.title](E, T).\"", top = "const val ALIAS = \"emp\""))
        probe(closed("input(\"emp\", emps)\ninput(\"boss\", bosses, alias = alias) // hidden\n+\"x(E, T) :- [emp.title](E, T).\"", top = "val alias = \"emp\""))
    }

    test("an alias given through a context parameter") {
        probe(
            closed(
                "input(\"emp\", emps)\naddBoss() // hidden\n+\"x(E, T) :- [emp.title](E, T).\"",
                top = "context(m: AspModule) fun addBoss() { m.input(\"boss\", bosses, alias = \"emp\") }",
            ),
        )
    }

    test("an alias added to the val that holds the module, after a return in its lambda") {
        probe(
            """
            fun run(c: Boolean) = either {
                val m = aspModule {
                    input("emp", emps)
                    if (c) return@aspModule
                    +"x(E, T) :- [emp.title](E, T)."
                }
                m.input("boss", bosses, alias = "emp") // hidden
                m.solve(SolveOptions(models = 1))
            }.isRight()
            """.trimIndent(),
        )
    }

    test("a root that is the predicate of an entity a class refers to, and one an output registers") {
        probe(closed("input(\"emp\", emps)\n+\"x(B, T) :- [boss.title](B, T).\""))
        rejected(closed("input(\"emp\", emps)\n+\"x(B, T) :- [boss.name](B, T).\""), "KASP_NAVIGATION")
        probe(closed("output<Boss>(\"chief\")\n+\"x(B, T) :- [chief.title](B, T).\""))
    }

    test("two classes with the same columns for the root's predicate, one of them in a branch") {
        probe(closed("if (c) input(\"p\", twins) // hidden\ninput(\"p\", bosses)\n+\"x(P, T) :- [p.tags](P, T).\""))
    }

    test("a source with columns of the root's predicate: before its input the predicate has no class, after it the class stays") {
        probe(closed("input(\"p\", twins)\nsource(\"p\", listOf(\"id\", \"title\")) { emptyList() }\n+\"x(P, T) :- [p.tags](P, T).\""))
        // Kasp rejects this one ("'p' is not mapped to a class"); the plug-in misses it: a source leaves its predicate unknown.
        val (found, accepted) = outcome(closed("source(\"p\", listOf(\"id\", \"title\")) { emptyList() }\ninput(\"p\", twins)\n+\"x(P, T) :- [p.tags](P, T).\""))
        accepted.shouldBeEmpty()
        found.shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // Classes on the path.
    // ---------------------------------------------------------------------------------------------

    test("an overriding property as an entity's key, and a list of such entities") {
        probe(closed("input(\"kennel\", listOf(Kennel(1, listOf(Dog(\"rex\", true)))))\n+\"x(K, B) :- [kennel.dogs.barks](K, B).\""))
        rejected(closed("input(\"kennel\", listOf(Kennel(1, listOf(Dog(\"rex\", true)))))\n+\"x(K, B) :- [kennel.dogs.bark](K, B).\""), "KASP_NAVIGATION")
    }

    test("a plain constructor parameter that is an inherited property") {
        probe(closed("input(\"cat\", listOf(Cat(\"tom\", 1)))\n+\"x(I, N) :- [cat.name](I, N).\""))
    }

    test("a nullable reference and an embedded value on the path") {
        probe(closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.boss.title](E, T). y(E, C, Z) :- [emp.addr](E, C, Z).\""))
        rejected(closed("input(\"emp\", emps)\n+\"y(E, C) :- [emp.addr.city](E, C).\""), "KASP_NAVIGATION")
    }

    test("a generic class without a property of its type parameter") {
        probe(closed("input(\"t\", listOf(Tagged<String>(1, \"a\")))\n+\"x(I, T) :- [t.tag](I, T).\""))
        rejected(closed("input(\"t\", listOf(Tagged<String>(1, \"a\")))\n+\"x(I, T) :- [t.value](I, T).\""), "KASP_NAVIGATION")
    }

    test("a list of embedded values, a map, and a collection table") {
        probe(closed("input(\"g\", listOf(Group(1, listOf(Addr(\"Oslo\", 150)))))\n+\"x(G, C, Z) :- [g.homes](G, C, Z).\""))
        rejected(closed("input(\"g\", listOf(Group(1, listOf(Addr(\"Oslo\", 150)))))\n+\"x(G, C) :- [g.homes.city](G, C).\""), "KASP_NAVIGATION")
        probe(closed("input(\"r\", listOf(Rated(1, mapOf(Skill(\"k\", 1) to 2), setOf(\"b\"))))\n+\"x(R, S, N) :- [r.rates](R, S, N). y(R, B) :- [r.badges](R, B). z(R, B) :- [r.badge](R, B).\""))
        rejected(closed("input(\"r\", listOf(Rated(1, mapOf(Skill(\"k\", 1) to 2), setOf(\"b\"))))\n+\"x(R, S) :- [r.rates.level](R, S).\""), "KASP_NAVIGATION")
    }

    test("an association annotation through a typealias, by property and by predicate") {
        probe(closed("input(\"p\", listOf(Person(1, emptySet())))\n+\"x(P, F) :- [p.friends](P, F). y(P, F) :- [p.knows.knows](P, F).\""))
        rejected(closed("input(\"p\", listOf(Person(1, emptySet())))\n+\"x(P, F) :- [p.friend](P, F).\""), "KASP_NAVIGATION")
    }

    test("an entity with an embedded key: the path's key has two arguments") {
        probe(closed("input(\"b\", listOf(Box(Key(1, 2), 3)))\n+\"x(A, B, V) :- [b.v](A, B, V).\""))
        rejected(closed("input(\"b\", listOf(Box(Key(1, 2), 3)))\n+\"x(A, V) :- [b.v](A, V).\""), "KASP_NAVIGATION")
    }

    test("navigation in an aggregate and in a negated literal") {
        probe(closed("input(\"emp\", emps)\n+\"n(N) :- N = #count { S : [emp.skills](E, S) }. u(E) :- emp(id: E), not [emp.skills](E, kotlin).\""))
        rejected(closed("input(\"emp\", emps)\n+\"n(N) :- N = #count { S : [emp.skill](E, S) }.\""), "KASP_NAVIGATION")
    }

    test("another Mapper: a codec makes the class a basic value") {
        val custom = "mapper = Mapper { codec(Two::class, TwoCodec) }"
        probe(closed("input(\"t\", listOf(Two(1, 2)))\n+\"x(A) :- t(A).\"", mapper = custom))
        rejected(closed("input(\"t\", listOf(Two(1, 2)))\n+\"x(A) :- t(A).\""), "KASP_ARITY")
    }

    // ---------------------------------------------------------------------------------------------
    // Mapping errors.
    // ---------------------------------------------------------------------------------------------

    test("a class that kasp cannot map, in a returned module, and under another Mapper") {
        rejected("fun run(c: Boolean) = aspModule { input(\"bad\", listOf(Bad(\"a\", 1))) }\n", "KASP_MAPPING")
        probe("fun run(c: Boolean) = aspModule(mapper = Mapper { codec(Two::class, TwoCodec) }) { input(\"t\", listOf(Two(1, 2))); +\"x(A) :- t(A).\" }\n")
    }

    // ---------------------------------------------------------------------------------------------
    // Session increments.
    // ---------------------------------------------------------------------------------------------

    test("control: an increment's own input gives the arity, and its class that kasp cannot map is found") {
        rejected(session("input(\"node\", listOf(\"a\"))\n+\"p(X) :- node(X, Y).\""), "KASP_ARITY")
        rejected(session("input(\"bad\", listOf(Bad(\"a\", 1)))"), "KASP_MAPPING")
    }

    test("a text of an increment before its input, when the increment may be left before it") {
        probe(session("+\"p(X) :- node(X, Y).\"\nif (c) return@add\ninput(\"node\", listOf(\"a\"))"))
    }

    test("an increment of a session whose module has another Mapper") {
        probe(session("input(\"t\", listOf(Two(1, 2)))\n+\"x(A) :- t(A).\"", mapper = "mapper = Mapper { codec(Two::class, TwoCodec) }"))
    }

    test("an increment of a session held in a var, or made in a helper") {
        probe(
            """
            fun run(c: Boolean) = either {
                var s = aspModule(mapper = Mapper { codec(Two::class, TwoCodec) }) { }.session()
                s.add { input("t", listOf(Two(1, 2))); +"x(A) :- t(A)." }
            }.isRight()
            """.trimIndent(),
        )
        probe(
            """
            fun open(): AspSession = kasp { aspModule(mapper = Mapper { codec(Two::class, TwoCodec) }) { }.session() }
            fun run(c: Boolean) = either {
                val s = open()
                s.add { input("t", listOf(Two(1, 2))); +"x(A) :- t(A)." }
            }.isRight()
            """.trimIndent(),
        )
    }

    test("the declarations of the session's module are not relied on") {
        probe(session("+\"p(X) :- node(X).\"", base = "if (c) input(\"node\", listOf(Addr(\"Oslo\", 150)))"))
    }
})
