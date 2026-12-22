package io.kasp.check

import arrow.core.raise.either
import io.kasp.AspModule
import io.kasp.SolveOptions
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.shouldBe
import java.io.File
import java.net.URLClassLoader
import java.nio.file.Files

/**
 * Independent review of #18, stage 3 (51a88ab): probes for false errors of navigation paths, mapping errors and session
 * increments. Each snippet's `run(c)` either returns a module, which kasp then solves, or solves the module where it is
 * made (a closed scope) and returns whether kasp accepted it. It is compiled with the plug-in (findings as warnings, so
 * that the classes are written) and run for both values of `c`: a finding on a module that kasp accepts for some `c` is
 * a false error. Every statement a finding is about runs for both values of `c` here.
 *
 * A probe marks with `// hidden` the lines that declare what the plug-in must see or treat as unknown; without them the
 * same snippet must give a finding, which shows that the probe reaches the check it is about. Controls ([rejected]) hold
 * the plug-in to kasp where both must reject. No false error was found on 51a88ab; the probes are kept as guards. Three
 * tests record misses (kasp rejects, the plug-in is quiet), and one records that a call in a branch that never runs
 * (`if (OFF)` with a constant `false`) is still reported, as the design's rule for branches says.
 */
class Review18fSpec : FunSpec({
    val shared = """
        package r18f

        import io.kasp.mapping.AspAssociation
        import io.kasp.mapping.AspColumn
        import io.kasp.mapping.AspId
        import io.kasp.mapping.AspPredicate
        import io.kasp.mapping.AspTransient
        import jakarta.persistence.Column
        import jakarta.persistence.EmbeddedId
        import jakarta.persistence.Entity
        import jakarta.persistence.Id
        import jakarta.persistence.JoinTable
        import jakarta.persistence.ManyToMany
        import jakarta.persistence.OneToMany
        import jakarta.persistence.Table

        data class Boss(@AspId val id: Int, val title: String)
        data class Emp(@AspId val id: Int, val name: String, val boss: Boss?)
        data class Twin(@AspId val id: Int, val title: String, @AspAssociation val tags: Set<String>)
        data class Node(@AspId val id: Int, val parent: Node?)
        data class Owned(@AspId val owner: Boss, val v: Int)
        data class Holder(@AspId val id: Int, val o: Owned)
        data class Renamed(@AspId @AspColumn("rid") val id: Int, @AspColumn("t") val title: String)
        @Table(name = "staff") data class Staff(@Id val id: Int, @Column(name = "nm") val name: String)
        @Entity(name = "dept") data class Dept(@Id val id: Int, @OneToMany val staff: List<Staff>)
        class ParamId(@param:AspId val id: Int, val v: Int)
        class FieldId(@field:AspId val id: Int, val v: Int)
        class PropertyId(@property:AspId val id: Int, val v: Int)
        class NoId(val id: Int, val v: Int)
        open class Base(@AspId open val id: Int)
        class Derived(override val id: Int, val x: Int) : Base(id)
        abstract class Shape(val sides: Int)
        sealed class Animal(val legs: Int)
        interface Iface { val x: Int }
        data class BadEnt(@AspId val id: Int, val tags: List<String>)
        class PlainTransient(@AspId val id: Int, @AspTransient note: String)
        class TransientGeneric<T>(@AspId val id: Int, @AspTransient val t: T? = null)
        class Bad(val a: String, b: Int)
        typealias Chief = Boss
        data class Club(@Id val id: Int, @ManyToMany @JoinTable(name = "member") val members: Set<Emp>)
        data class Pair2(@AspId val a: Int, @AspId val b: Int, val v: Int)
        data class RefP(@AspId val id: Int, val p: Pair2)
        data class Addr(val city: String, val zip: Int)
        class Gallery(@AspId val id: Int, @AspAssociation val homes: Array<Addr>)
        class IntsOwner(@AspId val id: Int, @AspAssociation val ints: IntArray)
        data class MutA(@AspId val id: Int, val b: MutB?)
        data class MutB(@AspId val id: Int, val a: MutA?)
        interface HasId { val id: Int }
        data class Impl(@AspId override val id: Int, val v: Int) : HasId
        @AspPredicate("chief") data class Ch(@AspId val id: Int, val title: String)
        data class EmpCh(@AspId val id: Int, val ch: Ch)
        data class SelfKey(@EmbeddedId val key: SelfKey?, val v: Int)
        data class RefSelfKey(@AspId val id: Int, val s: SelfKey?)

        val emps = listOf(Emp(1, "ann", Boss(7, "cto")))
        val bosses = listOf(Boss(7, "cto"))
        val twins = listOf(Twin(7, "cto", setOf("x")))
    """.trimIndent()
    val header = "package snippet\n\nimport arrow.core.raise.either\nimport io.kasp.*\nimport io.kasp.mapping.Mapper\nimport r18f.*\n\n"
    val ignored = setOf("KASP_INCOMPLETE", "KASP_CHECK_FAILED")

    /** The findings of [snippet], compiled with the plug-in, and the values of `c` for which kasp accepts the module. */
    fun outcome(snippet: String): Pair<List<Diagnostic>, List<Boolean>> {
        val dir = Files.createTempDirectory("r18f").toFile()
        try {
            val out = File(dir, "out")
            val diagnostics = Compiler.compile(
                mapOf("Shared.kt" to shared, "Snippet.kt" to header + snippet),
                listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"),
                output = out,
            )
            diagnostics.filter { it.isError }.map { it.toString() }.shouldBeEmpty()
            val findings = diagnostics.filter { it.name != null && it.name !in ignored }
            val loader = URLClassLoader(arrayOf(out.toURI().toURL()), Review18fSpec::class.java.classLoader)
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
        val (found, accepted) = outcome(snippet)
        accepted.shouldBeEmpty()
        found.mapNotNull { it.name }.shouldContain(name)
    }

    /** No false error in [snippet]; and without its `// hidden` lines, if any, a finding. */
    fun probe(snippet: String) {
        val (found, accepted) = outcome(snippet)
        withClue("kasp must accept the probe for some c, else it shows nothing") { accepted.shouldNotBeEmpty() }
        found.map { "$it (kasp accepts with c = $accepted)" }.shouldBeEmpty()
        if ("// hidden" in snippet) findings(snippet.lines().filterNot { "// hidden" in it }.joinToString("\n")).shouldNotBeEmpty()
    }

    /** A module made by `aspModule { [body] }` and solved where it is made, so that its scope is closed. */
    fun closed(body: String, top: String = ""): String =
        "$top\n\nfun run(c: Boolean) = either {\n    aspModule {\n${body.prependIndent("        ")}\n    }.solve(SolveOptions(models = 1))\n}.isRight()\n"

    // ---------------------------------------------------------------------------------------------
    // Navigation: classes on the path.
    // ---------------------------------------------------------------------------------------------

    test("a self-reference: a path through the same entity twice") {
        probe(closed("input(\"node\", listOf(Node(1, Node(2, null))))\n+\"x(N, G) :- [node.parent.parent](N, G). y(N, I) :- [node.parent.parent.id](N, I).\""))
        rejected(closed("input(\"node\", listOf(Node(1, null)))\n+\"x(N, G) :- [node.parent.parent.name](N, G).\""), "KASP_NAVIGATION")
    }

    test("a reference to an entity whose key is itself a reference: keyColumnsOf takes all columns of the key's class") {
        probe(closed("input(\"h\", emptyList<Holder>())\n+\"x(H, A, B) :- [h.o](H, A, B). y(H, V) :- [h.o.v](H, V).\""))
        rejected(closed("input(\"h\", emptyList<Holder>())\n+\"x(H, A) :- [h.o](H, A).\""), "KASP_NAVIGATION")
    }

    test("renamed columns: a step is the property's name, not its column's") {
        probe(closed("input(\"r\", listOf(Renamed(1, \"a\")))\n+\"x(I, T) :- [r.title](I, T).\""))
        rejected(closed("input(\"r\", listOf(Renamed(1, \"a\")))\n+\"x(I, T) :- [r.t](I, T).\""), "KASP_NAVIGATION")
    }

    test("JPA names: an association whose predicate is the element class's predicate, registered first without a class") {
        probe(closed("input(listOf(Dept(1, listOf(Staff(2, \"bo\")))))\n+\"x(D, N) :- [dept.staff.name](D, N).\""))
        // kasp registers the association `staff` before the class Staff: the root `staff` is not mapped to a class.
        rejected(closed("input(listOf(Dept(1, listOf(Staff(2, \"bo\")))))\n+\"x(S, N) :- [staff.name](S, N).\""), "KASP_NAVIGATION")
    }

    test("@AspId with the use-site targets param, field and property") {
        probe(closed("input(\"p\", listOf(ParamId(1, 2)))\n+\"x(I, V) :- [p.v](I, V).\""))
        probe(closed("input(\"p\", listOf(FieldId(1, 2)))\n+\"x(I, V) :- [p.v](I, V).\""))
        probe(closed("input(\"p\", listOf(PropertyId(1, 2)))\n+\"x(I, V) :- [p.v](I, V).\""))
        rejected(closed("input(\"p\", listOf(NoId(1, 2)))\n+\"x(I, V) :- [p.v](I, V).\""), "KASP_NAVIGATION")
    }

    test("an overriding key property whose @AspId is on the overridden property only") {
        // kotlin-reflect reads the annotations of the overriding property only: Derived is no entity, for kasp and the plug-in.
        rejected(closed("input(\"d\", listOf(Derived(1, 2)))\n+\"x(I, V) :- [d.x](I, V).\""), "KASP_NAVIGATION")
    }

    test("transient: a plain parameter, and a generic class whose type parameter is only in a transient property") {
        rejected(closed("input(\"p\", listOf(PlainTransient(1, \"n\")))\n+\"x(I, V) :- [p.note](I, V).\""), "KASP_NAVIGATION")
        probe(closed("input(\"t\", listOf(TransientGeneric<String>(1)))\n+\"x(I, J) :- [t.id](I, J).\""))
        rejected(closed("input(\"t\", listOf(TransientGeneric<String>(1)))\n+\"x(I, J) :- [t.t](I, J).\""), "KASP_NAVIGATION")
    }

    // ---------------------------------------------------------------------------------------------
    // Navigation: roots.
    // ---------------------------------------------------------------------------------------------

    test("an alias that makes a class's predicate stand for another input of another class") {
        probe(closed("input(\"emp\", emps)\ninput(\"x\", twins, alias = \"boss\") // hidden\n+\"y(B, T) :- [boss.tags](B, T).\""))
        probe(closed("input(\"x\", twins, alias = \"boss\") // hidden\ninput(\"emp\", emps)\n+\"y(B, T) :- [boss.tags](B, T).\""))
    }

    test("a root predicate that an earlier input registers as an association (no class), and one it registers after") {
        rejected(closed("input(\"t\", twins)\ninput(\"tags\", bosses)\n+\"y(B, T) :- [tags.title](B, T).\""), "KASP_NAVIGATION")
        probe(closed("input(\"tags\", bosses)\ninput(\"t\", twins)\n+\"y(B, T) :- [tags.title](B, T).\""))
    }

    test("an entity used as the key of a map input registers no root; an array input and a typealias do") {
        rejected(closed("input(\"m\", mapOf(Boss(7, \"cto\") to 1))\n+\"y(B, T) :- [boss.title](B, T).\""), "KASP_NAVIGATION")
        probe(closed("input(\"a\", arrayOf(Boss(7, \"cto\")))\n+\"y(B, T) :- [a.title](B, T).\""))
        rejected(closed("input(\"a\", arrayOf(Boss(7, \"cto\")))\n+\"y(B, T) :- [a.name](B, T).\""), "KASP_NAVIGATION")
        probe(closed("input(\"c\", listOf<Chief>(Boss(7, \"cto\")))\n+\"y(B, T) :- [c.title](B, T).\""))
    }

    test("a source with columns for a root that only an output maps (a miss: kasp rejects, the plug-in is quiet)") {
        val (found, accepted) = outcome(closed("output<Boss>(\"chief\")\nsource(\"chief\", listOf(\"id\", \"title\")) { emptyList() }\n+\"x(B, T) :- [chief.title](B, T).\""))
        accepted.shouldBeEmpty()
        found.shouldBeEmpty()
    }

    // ---------------------------------------------------------------------------------------------
    // Mapping errors.
    // ---------------------------------------------------------------------------------------------

    test("outputs of an abstract class and of a sealed class with a primary constructor map; an interface does not") {
        probe(closed("output<Shape>(\"s\")\noutput<Animal>(\"a\")"))
        rejected(closed("output<Iface>(\"i\")"), "KASP_MAPPING")
    }

    test("an entity that cannot be mapped, as the value of a map input (a miss: collectSchemas maps only its key, FactWriter all of it)") {
        val (found, accepted) = outcome(closed("input(\"m\", emptyMap<Int, BadEnt>())"))
        accepted.shouldBeEmpty()
        found.shouldBeEmpty()
        probe(closed("input(\"m\", emptyMap<Int, BadEnt>())\n+\"x(K, B) :- m(K, B).\"").replace(".solve(SolveOptions(models = 1))", ".program()"))
        rejected(closed("input(\"b\", emptyList<BadEnt>())"), "KASP_MAPPING")
    }

    test("a mapping error in a while loop, in a for loop (a miss: a for loop that uses the module is an escape) and in a returned module chained on aspModule") {
        rejected(closed("var i = 0\nwhile (i++ < 2) input(\"bad\", listOf(Bad(\"a\", 1)))"), "KASP_MAPPING")
        val (found, accepted) = outcome(closed("for (i in 0..1) input(\"bad\", listOf(Bad(\"a\", 1)))"))
        accepted.shouldBeEmpty()
        found.shouldBeEmpty()
        rejected("fun run(c: Boolean) = aspModule { }.input(\"bad\", listOf(Bad(\"a\", 1)))\n", "KASP_MAPPING")
    }

    // ---------------------------------------------------------------------------------------------
    // Session increments.
    // ---------------------------------------------------------------------------------------------

    test("an increment added in a loop, its input in a branch") {
        probe(
            """
            fun run(c: Boolean) = either {
                val s = Kasp.session("")
                for (i in 0..1) s.add {
                    if (c) // hidden
                        input("node", listOf("a"))
                    +"p(X) :- node(X, Y)."
                }
            }.isRight()
            """.trimIndent(),
        )
    }

    test("an increment whose input goes to another module through with(...), and one in a lambda never called") {
        probe(
            """
            fun run(c: Boolean) = either {
                val other = aspModule { }
                val s = Kasp.session("")
                s.add {
                    with(other) { input("node", listOf("a")) }
                    +"p(X) :- node(X, Y)."
                }
                s.add {
                    val f = { input("edge", listOf("a")) }
                    +"q(X) :- edge(X, Y)."
                }
            }.isRight()
            """.trimIndent(),
        )
        rejected(
            """
            fun run(c: Boolean) = either {
                val s = Kasp.session("")
                s.add {
                    input("node", listOf("a"))
                    +"p(X) :- node(X, Y)."
                }
            }.isRight()
            """.trimIndent(),
            "KASP_ARITY",
        )
    }

    test("an increment that passes itself on before its input: the input still gives the arity") {
        rejected(
            """
            fun helper(m: AspModule) { m.source("node", listOf("v")) { emptyList() } }
            fun run(c: Boolean) = either {
                val s = Kasp.session("")
                s.add {
                    helper(this)
                    input("node", listOf("a"))
                    +"p(X) :- node(X, Y)."
                }
            }.isRight()
            """.trimIndent(),
            "KASP_ARITY",
        )
    }

    // ---------------------------------------------------------------------------------------------
    // Suppression.
    // ---------------------------------------------------------------------------------------------

    test("@Suppress silences navigation paths, mapping errors and increments") {
        findings("@Suppress(\"KASP_NAVIGATION\")\n" + closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.title](E, T). y(E) :- [emp.name](E).\"")).shouldBeEmpty()
        findings("@Suppress(\"KASP_MAPPING\")\nfun run(c: Boolean) = aspModule { input(\"bad\", listOf(Bad(\"a\", 1))) }\n").shouldBeEmpty()
        findings(
            "@Suppress(\"KASP_ARITY\", \"KASP_MAPPING\")\n" +
                "fun run(c: Boolean) = either { Kasp.session(\"\").add { input(\"node\", listOf(\"a\")); input(\"bad\", listOf(Bad(\"a\", 1))); +\"p(X) :- node(X, Y).\" } }.isRight()\n",
        ).shouldBeEmpty()
        // Controls: the same without @Suppress.
        findings(closed("input(\"emp\", emps)\n+\"x(E, T) :- [emp.title](E, T). y(E) :- [emp.name](E).\"")).shouldContain("KASP_NAVIGATION")
        findings("fun run(c: Boolean) = either { Kasp.session(\"\").add { input(\"node\", listOf(\"a\")); +\"p(X) :- node(X, Y).\" } }.isRight()\n")
            .shouldContain("KASP_ARITY")
    }

    // ---------------------------------------------------------------------------------------------
    // Second round.
    // ---------------------------------------------------------------------------------------------

    test("a root that an input, an output, a declared schema and a source without columns all name") {
        probe(closed("input(\"emp\", emps)\noutput<Twin>(\"boss\")\nschema(\"boss\", \"id\", \"title\")\nsource(\"boss\") { emptyList() }\n+\"y(B, T) :- [boss.title](B, T).\""))
        rejected(closed("input(\"emp\", emps)\noutput<Twin>(\"boss\")\nschema(\"boss\", \"id\", \"title\")\nsource(\"boss\") { emptyList() }\n+\"y(B, T) :- [boss.tags](B, T).\""), "KASP_NAVIGATION")
    }

    test("a navigation atom that continues the statement of the text before it") {
        probe(closed("input(\"emp\", emps)\n+\"p(E) :- emp(E, N, B), \" // hidden\n+\"[emp.boss](E, B).\""))
    }

    test("an alias added after a solve made only in a branch") {
        probe(
            """
            fun run(c: Boolean) = either {
                val m = aspModule {
                    input("emp", emps)
                    +"x(E, T) :- [emp.title](E, T)."
                }
                if (c) m.program()
                m.input("boss", bosses, alias = "emp")
                m.solve(SolveOptions(models = 1))
            }.isRight()
            """.trimIndent(),
        )
    }

    test("JPA @ManyToMany with @JoinTable: by property and by predicate") {
        probe(closed("input(\"club\", listOf(Club(1, setOf(Emp(2, \"bo\", null)))))\n+\"x(C, N) :- [club.members.name](C, N). y(C, N) :- [club.member.name](C, N).\""))
        rejected(closed("input(\"club\", listOf(Club(1, emptySet())))\n+\"x(C, N) :- [club.members.title](C, N).\""), "KASP_NAVIGATION")
    }

    test("a composite key of two @AspId columns, and a reference to such an entity") {
        probe(closed("input(\"r\", listOf(RefP(1, Pair2(2, 3, 4))))\n+\"x(I, A, B) :- [r.p](I, A, B). y(I, V) :- [r.p.v](I, V). z(A, B, V) :- [pair2.v](A, B, V).\""))
        rejected(closed("input(\"r\", listOf(RefP(1, Pair2(2, 3, 4))))\n+\"x(I, A) :- [r.p](I, A).\""), "KASP_NAVIGATION")
    }

    test("an association of an array of embedded values; one of an IntArray cannot be mapped") {
        probe(closed("input(\"g\", emptyList<Gallery>())\n+\"x(G, C, Z) :- [g.homes](G, C, Z).\""))
        rejected(closed("input(\"g\", emptyList<Gallery>())\n+\"x(G, C) :- [g.homes](G, C).\""), "KASP_NAVIGATION")
        rejected(closed("input(\"i\", emptyList<IntsOwner>())"), "KASP_MAPPING")
    }

    test("two entities that refer to each other, and a key property that overrides an interface's") {
        probe(closed("input(\"a\", listOf(MutA(1, MutB(2, null))))\n+\"x(X, Y) :- [a.b.a.b.id](X, Y). y(X, Y) :- [mutB.a](X, Y).\""))
        rejected(closed("input(\"a\", listOf(MutA(1, null)))\n+\"x(X, Y) :- [a.b.a.c](X, Y).\""), "KASP_NAVIGATION")
        probe(closed("input(\"i\", listOf(Impl(1, 2)))\n+\"x(I, V) :- [i.v](I, V).\""))
    }

    test("a root that a referenced class's @AspPredicate names") {
        probe(closed("input(\"e\", listOf(EmpCh(1, Ch(2, \"cto\"))))\n+\"x(I, T) :- [chief.title](I, T). y(I, T) :- [e.ch.title](I, T).\""))
        rejected(closed("input(\"e\", listOf(EmpCh(1, Ch(2, \"cto\"))))\n+\"x(I, T) :- [ch.title](I, T).\""), "KASP_NAVIGATION")
    }

    test("an input in a branch whose condition is a constant false is still reported (a call that never runs)") {
        val (found, accepted) = outcome(closed("if (OFF) input(\"bad\", listOf(Bad(\"a\", 1)))", top = "const val OFF = false"))
        accepted shouldBe listOf(false, true)
        found.mapNotNull { it.name } shouldBe listOf("KASP_MAPPING")
    }

    test("an entity whose @EmbeddedId is its own class: no finding kasp does not confirm") {
        falseErrors(closed("input(\"s\", emptyList<SelfKey>())")).shouldBeEmpty()
        falseErrors(closed("input(\"r\", emptyList<RefSelfKey>())\n+\"x(I, V) :- [r.s.v](I, V).\"")).shouldBeEmpty()
        falseErrors(closed("input(\"r\", emptyList<RefSelfKey>())\n+\"x(I, V) :- [r.s](I, V).\"")).shouldBeEmpty()
    }
})
