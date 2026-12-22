package io.kasp.check

import arrow.core.raise.either
import io.kasp.KaspException
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.shouldBe
import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSeverity
import java.io.File
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files

/**
 * Stage 3: navigation atoms checked against the classes of the module's inputs and outputs, mapping errors at
 * `input` and `output`, and the increments of sessions, with the positions of the findings. Each expected finding is
 * an error that kasp raises when the module is solved (the snippets are also run, below); the snippets without
 * findings are those where kasp may accept the module, or where the plug-in cannot be sure.
 */
class NavigationPluginSpec : FunSpec({
    val classes = """
        package nav

        import io.kasp.mapping.AspAssociation
        import io.kasp.mapping.AspId
        import io.kasp.mapping.AspTransient
        import jakarta.persistence.ElementCollection
        import jakarta.persistence.CollectionTable
        import jakarta.persistence.Id
        import jakarta.persistence.JoinTable
        import jakarta.persistence.ManyToMany

        data class Skill(@AspId val name: String, val crucial: Boolean)
        data class Address(val city: String, val zip: Int)
        data class Boss(@AspId val id: Int, val name: String)
        data class Employee(
            @AspId val id: Int,
            val name: String,
            val address: Address,
            @AspAssociation("hasSkill") val skills: Set<Skill>,
            @AspAssociation val tags: List<String>,
            @AspAssociation val homes: List<Address>,
            @AspAssociation val rates: Map<Skill, Int>,
            val boss: Boss?,
            @AspTransient val note: String = "",
        )
        data class Worker(@Id val id: Int, @ManyToMany @JoinTable(name = "knows") val skills: Set<Skill>, @ElementCollection @CollectionTable(name = "badge") val badges: Set<String>)
        data class Plain(val x: Int)
        data class Arc(val from: String, val to: String)
        class Bad(val a: String, b: Int)
        data class Untagged(@AspId val id: Int, val tags: List<String>)
        data class Twin(@AspId val id: Int, val name: String)
    """.trimIndent()

    val source = """
        package snippets

        import io.kasp.AspModule
        import io.kasp.Kasp
        import io.kasp.aspModule
        import io.kasp.kasp
        import nav.*

        fun paths(emps: List<Employee>) = kasp {
            aspModule {
                input("emp", emps)
                +"a(E, S) :- [emp.skills](E, S). b(E, S) :- [emp.hasSkill](E, S)."
                +"c(E, C) :- [emp.address](E, C)."
                +"d(E) :- [emp.salary](E, X)."
                +"e(E) :- [emp.name.first](E, X)."
                +"f(E) :- [emp.note](E, X)."
                +"g(E, N) :- [emp.boss.name](E, N). h(E, C) :- [emp.skills.crucial](E, C)."
                +"i(E) :- [emp.tags.x](E, T)."
                +"j(E) :- [staff.skills](E, S)."
                +"k(E, C, Z) :- [emp.homes](E, C, Z). l(E, S, R) :- [emp.rates](E, S, R). m(S, C) :- [skill.crucial](S, C)."
                +"n(E) :- [emp.rates.name](E, X)."
            }.solve()
        }

        fun roots(names: List<String>, plain: List<Plain>, emps: List<Employee>, workers: List<Worker>) = kasp {
            val m = aspModule {
                input("name", names)
                input("plain", plain)
                input("emp", emps, alias = "e")
                input(workers)
            }
            m += "a(X) :- [name.x](X, Y)."
            m += "b(X) :- [plain.x](X, Y)."
            m += "c(E, S) :- [e.skills](E, S). d(E) :- [e.salary](E, X)."
            m += "w(W, S) :- [worker.knows](W, S). v(W, B) :- [worker.badge](W, B). u(W) :- [worker.badges](W)."
            m.solve()
        }

        fun mapping(): AspModule = aspModule {
            input("bad", listOf<Bad>())
            output<Untagged>("untagged")
        }

        fun sessions(arcs: Set<Arc>) = kasp {
            val m = aspModule { input("arc", arcs) }
            val s = m.session()
            s.add {
                input("node", listOf("a"))
                +"p(X) :- node(X, Y)."
                input("arcs", listOf(Arc("a", "b")))
                input("arcs", listOf("a"))
            }
            Kasp.session("").add { input("bad", listOf<Bad>()) }
        }
    """.trimIndent()

    val quiet = """
        package quiet

        import io.kasp.AspModule
        import io.kasp.aspModule
        import io.kasp.kasp
        import io.kasp.mapping.Mapper
        import nav.*

        fun helper(m: AspModule) = Unit

        // Returned: the caller may add an input whose alias is emp, which the path then starts from.
        fun open(emps: List<Employee>) = aspModule {
            input("emp", emps)
            +"d(E) :- [emp.salary](E, X)."
        }

        fun branch(emps: List<Employee>, c: Boolean) = kasp {
            aspModule {
                if (c) input("emp", emps)
                +"d(E) :- [emp.salary](E, X)."
            }.solve()
        }

        // Another input may make emp the alias of boss, when c holds.
        fun aliasInBranch(emps: List<Employee>, bosses: List<Boss>, c: Boolean) = kasp {
            aspModule {
                input("emp", emps)
                if (c) input("boss", bosses, alias = "emp")
                +"s(E, S) :- [emp.skills](E, S)."
            }.solve()
        }

        fun escaped(emps: List<Employee>) = kasp {
            aspModule {
                input("emp", emps)
                helper(this)
                +"d(E) :- [emp.salary](E, X)."
            }.solve()
        }

        fun customMapper(emps: List<Employee>) = kasp {
            aspModule(mapper = Mapper { }) {
                input("emp", emps)
                +"d(E) :- [emp.salary](E, X)."
            }.solve()
        }

        // The class of the input is a type parameter: not known at compile time.
        inline fun <reified T> generic(values: List<T>) = kasp {
            aspModule {
                input("box", values)
                +"d(E) :- [box.value.x](E, X)."
            }.solve()
        }

        // A source may register emp first, with columns of its own.
        fun sourceFirst(emps: List<Employee>) = kasp {
            aspModule {
                source("emp") { emptyList() }
                input("emp", emps)
                +"d(E) :- [emp.salary](E, X)."
            }.solve()
        }

        // Two classes with the same columns: which mapping wins depends on the order, which a branch leaves open.
        fun twins(bosses: List<Boss>, twins: List<Twin>, c: Boolean) = kasp {
            aspModule {
                if (c) input("p", twins)
                input("p", bosses)
                +"d(E) :- [p.salary](E, X)."
            }.solve()
        }

        // A mapping error in a module with another Mapper: a codec may make the class a basic value.
        fun mappingCustom() = aspModule(mapper = Mapper { }) { input("bad", listOf<Bad>()) }

        // A module passed in: its Mapper is not known.
        fun mappingParameter(m: AspModule) = m.input("bad", listOf<Bad>())

        // The session's module has another Mapper; and the session comes from a parameter.
        fun sessionCustom() = kasp {
            val s = aspModule(mapper = Mapper { }).session()
            s.add { input("bad", listOf<Bad>()) }
        }

        fun sessionParameter(s: io.kasp.AspSession) = kasp { s.add { input("bad", listOf<Bad>()); +"p(X) :- arc(X, Y, Z)." } }

        // The arity of arc comes from the session's module, which the plug-in does not read for increments.
        fun sessionBase(arcs: Set<Arc>) = kasp {
            val s = aspModule { input("arc", arcs) }.session()
            s.add { +"p(X) :- arc(X)." }
        }

        // A text before the input of an increment, when the increment may be left before it.
        fun sessionReturn(c: Boolean) = kasp {
            val s = aspModule { }.session()
            s.add {
                +"p(X) :- node(X, Y)."
                if (c) return@add
                input("node", listOf("a"))
            }
        }
    """.trimIndent()

    fun at(source: String, piece: String, index: Int = 0): Pair<Int, Int> {
        val from = source.indexOf(piece)
        require(from >= 0) { "'$piece' not in the snippet" }
        val offset = from + index
        val line = source.substring(0, offset).count { it == '\n' } + 1
        val column = offset - source.lastIndexOf('\n', offset - 1)
        return line to column
    }

    val dir = Files.createTempDirectory("kasp-nav").toFile()
    val out = File(dir, "out")
    val diagnostics = try {
        Compiler.compile(
            mapOf("Classes.kt" to classes, "Snippets.kt" to source, "Quiet.kt" to quiet),
            listOf("-Xreport-all-warnings", "-P", "plugin:io.kasp.check:severity=warning"),
            output = out,
        )
    } catch (e: Throwable) {
        dir.deleteRecursively()
        throw e
    }
    afterSpec { dir.deleteRecursively() }

    fun found(file: String) = diagnostics.filter { File(it.file).name == file && it.name != null }.map { Triple(it.name, it.line, it.column) }

    fun expect(source: String, vararg findings: Triple<String, String, Int>) = findings.map { (name, piece, index) ->
        val (line, column) = at(source, piece, index)
        Triple(name, line, column)
    }

    test("no other diagnostics than kasp-check's") {
        diagnostics.filter { it.name == null && it.severity != CompilerMessageSeverity.WARNING && it.severity != CompilerMessageSeverity.INFO }.shouldBeEmpty()
    }

    test("findings on navigation, mappings and increments, at the step, the root or the path") {
        found("Snippets.kt") shouldContainExactlyInAnyOrder expect(
            source,
            Triple("KASP_NAVIGATION", "[emp.address](E, C)", 0), // the embedded address has two columns: emp, city, zip
            Triple("KASP_NAVIGATION", "salary](E, X)", 0),
            Triple("KASP_NAVIGATION", "first](E, X)", 0),
            Triple("KASP_NAVIGATION", "note](E, X)", 0),
            Triple("KASP_NAVIGATION", "x](E, T)", 0),
            Triple("KASP_NAVIGATION", "staff.skills", 0),
            Triple("KASP_NAVIGATION", "name](E, X)", 0), // a map's values end the path
            Triple("KASP_NAVIGATION", "name.x](X, Y)", 0),
            Triple("KASP_NAVIGATION", "plain.x](X, Y)", 0),
            Triple("KASP_NAVIGATION", "salary](E, X).\"\n    m += \"w", 0),
            Triple("KASP_NAVIGATION", "[worker.badges](W)", 0), // a property's name, not the table's: worker, badge
            Triple("KASP_MAPPING", "input(\"bad\", listOf<Bad>())\n    output", 0),
            Triple("KASP_MAPPING", "output<Untagged>", 0),
            Triple("KASP_ARITY", "node(X, Y)", 0),
            Triple("KASP_ARITY", "input(\"arcs\", listOf(\"a\"))", 0),
            Triple("KASP_MAPPING", "input(\"bad\", listOf<Bad>()) }\n}", 0),
        )
    }

    test("nothing where kasp may accept the module or the plug-in cannot be sure") {
        found("Quiet.kt").shouldBeEmpty()
    }

    test("the messages are kasp's") {
        val messages = diagnostics.map { it.message }
        messages shouldContain "ASP: predicate 'employee' has no column 'salary' (columns: id, name, address, skills, tags, homes, rates, boss, note) [KASP_NAVIGATION]"
        messages shouldContain "ASP: cannot map [emp.name.first]: cannot navigate past a basic value at 'first' [KASP_NAVIGATION]"
        messages shouldContain "ASP: cannot map [emp.note]: 'note' is transient [KASP_NAVIGATION]"
        messages shouldContain "ASP: no schema is known for predicate 'staff' [KASP_NAVIGATION]"
        messages shouldContain "ASP: cannot map [name.x]: 'name' is not mapped to a class [KASP_NAVIGATION]"
        messages shouldContain "ASP: cannot map [plain.x]: navigation must start from an entity (a class with an @AspId) [KASP_NAVIGATION]"
        messages shouldContain "ASP: predicate '[emp.address]' is mapped with arity 3 but used with arity 2 in: [emp.address](E,C) [KASP_NAVIGATION]"
        messages shouldContain "ASP: cannot map nav.Bad: constructor parameter 'b' is not a property [KASP_MAPPING]"
    }

    test("kasp raises an error in every snippet with a finding, and its message is the plug-in's") {
        val loader = URLClassLoader(arrayOf(out.toURI().toURL()), NavigationPluginSpec::class.java.classLoader)
        val facade = loader.loadClass("snippets.SnippetsKt")
        val emps = listOf<Any>()
        fun fails(name: String, vararg args: Any?): String? = try {
            val method = facade.methods.single { it.name == name }
            when (val r = method.invoke(null, *args)) {
                is io.kasp.AspModule -> either { r.solve().firstOrNull() }.leftOrNull()?.message
                else -> null
            }
        } catch (e: InvocationTargetException) {
            (e.targetException as? KaspException)?.error?.message ?: throw e
        }
        fails("paths", emps) shouldBe "predicate '[emp.address]' is mapped with arity 3 but used with arity 2 in: [emp.address](E,C)"
        fails("roots", emps, emps, emps, emps) shouldBe "cannot map [name.x]: 'name' is not mapped to a class"
        fails("mapping") shouldBe "cannot map nav.Bad: constructor parameter 'b' is not a property"
        fails("sessions", emptySet<Any>()) shouldBe "predicate 'arcs' is mapped with arity 2 but used with arity 1 in: conflicting mappings"
    }
})
