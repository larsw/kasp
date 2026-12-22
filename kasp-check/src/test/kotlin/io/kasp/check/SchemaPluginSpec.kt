package io.kasp.check

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import org.jetbrains.kotlin.cli.common.messages.CompilerMessageSeverity
import java.io.File

/**
 * Stage 2: module texts checked against the schemas of the module's inputs, outputs and declared schemas, with
 * the positions of the findings. Each expected finding is an error that kasp raises when the module is solved;
 * the modules without findings are those where kasp may accept the text, or where the plug-in cannot be sure.
 */
class SchemaPluginSpec : FunSpec({
    val source = """
        package snippets

        import io.kasp.AspModule
        import io.kasp.aspModule
        import io.kasp.kasp
        import io.kasp.relation
        import io.kasp.mapping.AspColumn
        import io.kasp.mapping.AspId
        import io.kasp.mapping.AspPredicate
        import io.kasp.mapping.AspTransient
        import io.kasp.mapping.Mapper

        data class Arc(val from: String, val to: String)
        data class Address(val city: String, val zip: Int)
        data class Person(val name: String, val age: Int, val address: Address)
        @AspPredicate("staff") data class Emp(@AspId val id: Int, @AspColumn("fullName") val name: String, @AspTransient val note: String = "")
        data class Assign(val emp: Emp, val day: Int)
        enum class Color { RED, GREEN }

        fun arity(arcs: Set<Arc>) = aspModule {
            input("arc", arcs)
            +"p(X) :- arc(X). q(X,Y) :- arc(X,Y)."
            +""${'"'}
                r(X) :- arc(X,Y,Z).
            ""${'"'}.trimIndent()
        }

        fun columns(people: List<Person>) = aspModule {
            input("person", people)
            +"old(N) :- person(name: N, agee: A), A > 70."
            +"city(C) :- person(address.city: C). zip(Z) :- person(address.zip: Z, adress.city: \"Oslo\")."
            +"person(name: bob, age: 3)."
        }

        fun entities(emps: List<Emp>, assigned: List<Assign>) = aspModule {
            input("assign", assigned)
            +"staff(fullName: ann). staff(id: 3, name: bob). a(E) :- assign(E, D, X). staff(X) :- a(X)."
        }

        fun outputs() = kasp {
            val m = aspModule {
                output<Emp>("emp")
                output(relation<Color>("color"))
                +"emp(fullName: zed). emp(id: 1). color(X, Y) :- emp(X, Y)."
            }
            m.solve()
        }

        fun declared() = kasp {
            val m = aspModule {
                schema("edge", "from", "to")
                +"e(X) :- edge(X). s(X) :- edge(src: X). t(X) :- edge(from: X)."
            }
            m += "u(X) :- edge(X, Y, Z)."
            m.solve()
        }

        fun missingSchema() = kasp { aspModule { +"p(X) :- q(name: X)." }.solve() }

        fun conflict() = aspModule {
            input("x", listOf(Address("Oslo", 150)))
            input("x", listOf(Person("ann", 31, Address("Oslo", 150))))
            input("x", setOf(Color.RED))
        }

        fun maps(homes: Map<String, Address>) = aspModule {
            input("home", homes)
            +"h(N) :- home(N, C). i(N) :- home(key: N, town: C). j(N) :- home(N, C, Z)."
        }

        fun before(arcs: Set<Arc>) = aspModule {
            +"p(X) :- arc(X)."
            input("arc", arcs)
        }

        // The text runs only if the lambda was not left before the input.
        fun leftEarlyInside(nodes: List<String>, early: Boolean) = aspModule {
            if (early) return@aspModule
            input("node", nodes)
            +"n(X) :- node(X, Y)."
        }

        // Inputs register before outputs, whatever the order of the code.
        fun conflictOrder() = aspModule {
            output<Arc>("y")
            input("y", listOf("ann"))
        }
    """.trimIndent()

    val quiet = """
        package quiet

        import io.kasp.AspModule
        import io.kasp.aspModule
        import io.kasp.kasp
        import io.kasp.mapping.Mapper

        data class Arc(val from: String, val to: String)
        data class Person(val name: String, val age: Int)
        class Box<T>(val value: T)

        fun helper(m: AspModule) = Unit

        fun branch(arcs: Set<Arc>, strict: Boolean) = aspModule {
            if (strict) input("arc", arcs)
            +"p(X) :- arc(X)."
        }

        fun escapedBefore(arcs: Set<Arc>) = aspModule {
            +"p(X) :- arc(X)."
            helper(this)
            input("arc", arcs)
        }

        fun solvedBefore(arcs: Set<Arc>) = kasp {
            val m = aspModule { +"p(X) :- arc(X)." }
            m.solve()
            m.input("arc", arcs)
        }

        fun leftBefore(arcs: Set<Arc>, early: Boolean) = aspModule {
            +"p(X) :- arc(X)."
            if (early) return@aspModule
            input("arc", arcs)
        }

        fun parameter(arcs: Set<Arc>, m: AspModule) {
            m.input("arc", arcs)
            m += "p(X) :- arc(X)."
        }

        fun customMapper(arcs: Set<Arc>) = aspModule(mapper = Mapper { }) {
            input("arc", arcs)
            +"p(X) :- arc(X)."
        }

        // Returned: the caller may declare another schema for edge, which replaces this one.
        fun declaredOpen() = aspModule {
            schema("edge", "from", "to")
            +"e(X) :- edge(X). s(X) :- edge(src: X)."
        }

        // Returned: another input for q may come first... no, inputs added later come after; but named notation
        // on a predicate without schema is an error only if nothing declares one, which the caller may do.
        fun noSchemaOpen() = aspModule { +"p(X) :- q(name: X)." }

        // An input before this one, in another function, may give person other column names.
        fun columnsAfterEscape(people: List<Person>) = aspModule {
            helper(this)
            input("person", people)
            +"old(N) :- person(nom: N)."
        }

        // kasp cannot map Box at all (a property of type T), which stage 3 reports; the arity is not checked.
        @Suppress("KASP_MAPPING")
        fun <T> generic(values: List<Box<T>>) = aspModule {
            input("box", values)
            +"b(X) :- box(X, Y)."
        }

        inline fun <reified T> reified(values: List<T>) = aspModule {
            input("v", values)
            +"v(1, 2, 3)."
        }

        fun templates(arcs: Set<Arc>, n: String) = aspModule {
            input("arc", arcs)
            +"p(X) :- arc(X), q(${'$'}n)."
        }

        fun predicateFromVariable(arcs: Set<Arc>, name: String) = aspModule {
            input(name, arcs)
            +"p(X) :- arc(X)."
        }

        // The input that conflicts with the output is not made when the lambda is left early.
        fun conflictAfterReturn(early: Boolean) = aspModule {
            output<Arc>("x")
            if (early) return@aspModule
            input("x", listOf("ann"))
        }

        // The text is added after the lambda, which may have been left before the input.
        fun leftInLambda(arcs: Set<Arc>, early: Boolean): AspModule {
            val mod = aspModule {
                if (early) return@aspModule
                input("arc", arcs)
            }
            mod += "p(X) :- arc(X)."
            return mod
        }

        // An alias and an extension are escapes: the schema of q and the input of person are not seen.
        fun aliasSchema() = aspModule {
            val m = this
            m.schema("q", "name")
            +"p(X) :- q(name: X)."
        }

        fun AspModule.addPeople(people: List<Person>) = input("person", people)

        fun viaExtension(people: List<Person>) = aspModule {
            addPeople(people)
            +"old(N) :- person(nom: N)."
        }

        fun conflictInBranch(arcs: Set<Arc>, both: Boolean) = aspModule {
            input("x", arcs)
            if (both) input("x", listOf("ann"))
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

    val diagnostics = Compiler.compile(mapOf("Schemas.kt" to source, "Quiet.kt" to quiet), listOf("-Xreport-all-warnings"))

    fun found(file: String) = diagnostics.filter { File(it.file).name == file }.map { Triple(it.name, it.line, it.column) }

    fun expect(source: String, vararg findings: Triple<String, String, Int>) = findings.map { (name, piece, index) ->
        val (line, column) = at(source, piece, index)
        Triple(name, line, column)
    }

    test("no other diagnostics than kasp-check's") {
        diagnostics.filter { it.name == null && it.severity != CompilerMessageSeverity.WARNING && it.severity != CompilerMessageSeverity.INFO }.shouldBeEmpty()
    }

    test("findings against the schemas, at the atom or column") {
        found("Schemas.kt") shouldContainExactlyInAnyOrder expect(
            source,
            Triple("KASP_ARITY", "arc(X). q", 0),
            Triple("KASP_ARITY", "arc(X,Y,Z)", 0),
            Triple("KASP_COLUMN", "agee", 0),
            Triple("KASP_COLUMN", "adress.city", 0),
            Triple("KASP_COLUMN", "person(name: bob, age: 3)", 0), // address.city and address.zip must be given in a head
            Triple("KASP_COLUMN", "staff(id: 3, name: bob)", 13), // the column is fullName
            Triple("KASP_ARITY", "assign(E, D, X)", 0), // a reference to an entity is its key: assign(emp, day)
            Triple("KASP_ARITY", "staff(X) :- a(X)", 0), // the entity referred to is registered too, with arity 2
            Triple("KASP_COLUMN", "emp(id: 1)", 0), // fullName must be given; id is generated
            Triple("KASP_ARITY", "color(X, Y)", 0),
            Triple("KASP_ARITY", "edge(X). s", 0),
            Triple("KASP_COLUMN", "src: X", 0),
            Triple("KASP_ARITY", "edge(X, Y, Z)", 0),
            Triple("KASP_SCHEMA", "q(name: X)", 0),
            Triple("KASP_ARITY", "input(\"x\", listOf(Person", 0),
            Triple("KASP_ARITY", "input(\"x\", setOf", 0),
            Triple("KASP_ARITY", "home(N, C).", 0), // the value is embedded: home(key, city, zip)
            Triple("KASP_COLUMN", "town", 0),
            Triple("KASP_ARITY", "arc(X).\"\n    input", 0),
            Triple("KASP_ARITY", "output<Arc>(\"y\")", 0),
            Triple("KASP_ARITY", "node(X, Y)", 0),
        )
    }

    test("nothing where kasp may accept the module or the plug-in cannot be sure") {
        found("Quiet.kt").shouldBeEmpty()
    }

    test("the messages are kasp's") {
        val messages = diagnostics.map { it.message }
        messages shouldContain "ASP: predicate 'person' has no column 'agee' (columns: name, age, address.city, address.zip) [KASP_COLUMN]"
        messages shouldContain "ASP: predicate 'y' is mapped with arity 1 but used with arity 2 in: conflicting mappings [KASP_ARITY]"
    }
})
