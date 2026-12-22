package io.kasp.check

import io.kasp.KaspError
import io.kasp.check.MappingModel.ClassMapping
import io.kasp.check.MappingModel.Field
import io.kasp.check.MappingModel.Shape
import io.kasp.check.ModuleScope.Declaration
import io.kasp.check.ModuleScope.Kind
import io.kasp.check.Navigation.Result
import io.kasp.check.Navigation.Root
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

/** [Navigation.check] and [ModuleScope.root] on hand-made class mappings, without the compiler. */
class NavigationModelSpec : FunSpec({
    fun cls(name: String) = ClassModel("t/$name", name, emptySet())
    val skillClass = cls("Skill")
    val bossClass = cls("Boss")
    val ghostClass = cls("Ghost")
    val addr = ClassMapping(cls("Addr"), "addr", listOf("city", "zip"), emptyList(), false, listOf(Field.Basic("city", 0), Field.Basic("zip", 1)))
    val skill = ClassMapping(skillClass, "skill", listOf("name", "level"), listOf(0), true, listOf(Field.Basic("name", 0), Field.Basic("level", 1)))
    val boss = ClassMapping(bossClass, "boss", listOf("id", "title"), listOf(0), true, listOf(Field.Basic("id", 0), Field.Basic("title", 1)))
    val emp = ClassMapping(
        cls("Emp"), "emp", listOf("id", "name", "addr_city", "addr_zip", "boss"), listOf(0), true,
        listOf(
            Field.Basic("id", 0),
            Field.Basic("name", 1),
            Field.Embedded("addr", addr),
            Field.Reference("boss", bossClass, 1),
            Field.Reference("ghost", ghostClass, 1),
            Field.Association("skills", "hasSkill", listOf("emp", "skill"), Shape.Entity(skillClass, listOf("name"), "skill"), null, 1, false),
            Field.Association("rates", "rates", listOf("emp", "skill", "value"), Shape.Basic, Shape.Entity(skillClass, listOf("name"), "skill"), 1, true),
            Field.Association("homes", "homes", listOf("emp", "city", "zip"), Shape.Embedded(addr), null, 1, false),
            Field.Transient("note"),
        ),
    )
    val known = mapOf(skillClass.id to skill, bossClass.id to boss)
    val mappings: (ClassModel) -> Mapped<ClassMapping> = { c -> known[c.id]?.let { Mapped.Known(it) } ?: Mapped.Unknown("not in the test") }

    fun check(text: String, arity: Int, root: Root = Root.Mapped(emp)): Result =
        Navigation.check(text.split('.'), arity, "atom", root, mappings)

    test("paths that kasp defines, with the arity of the root's key and of what the path ends at") {
        check("emp.name", 2) shouldBe Result.Fine
        check("emp.addr", 3) shouldBe Result.Fine
        check("emp.boss", 2) shouldBe Result.Fine
        check("emp.boss.title", 2) shouldBe Result.Fine
        check("emp.skills", 2) shouldBe Result.Fine
        check("emp.hasSkill.level", 2) shouldBe Result.Fine
        check("emp.rates", 3) shouldBe Result.Fine
        check("emp.homes", 3) shouldBe Result.Fine
    }

    test("the root: missing, not a class's, not an entity, not certain") {
        check("x.name", 2, Root.Missing) shouldBe Result.Error(KaspError.UnknownSchema("x"), 0)
        check("x.name", 2, Root.NotMapped) shouldBe Result.Error(KaspError.MappingError("[x.name]", "'x' is not mapped to a class"), 0)
        check("a.city", 2, Root.Mapped(addr)) shouldBe
            Result.Error(KaspError.MappingError("[a.city]", "navigation must start from an entity (a class with an @AspId)"), 0)
        check("x.name", 2, Root.Unknown) shouldBe Result.Unknown
    }

    test("steps: unknown, transient, past a basic value, past an embedded value or a map, in a class the plug-in does not know") {
        check("emp.title", 2) shouldBe Result.Error(KaspError.UnknownColumn("emp", "title", emp.fields.map { it.name }), 1)
        check("emp.note", 2) shouldBe Result.Error(KaspError.MappingError("[emp.note]", "'note' is transient"), 1)
        check("emp.name.x", 2) shouldBe Result.Error(KaspError.MappingError("[emp.name.x]", "cannot navigate past a basic value at 'x'"), 2)
        check("emp.addr.city", 2).shouldBeInstanceOf<Result.Error>().step shouldBe 2
        check("emp.rates.level", 2).shouldBeInstanceOf<Result.Error>().step shouldBe 2
        check("emp.homes.city", 2).shouldBeInstanceOf<Result.Error>().step shouldBe 2
        check("emp.boss.name", 2) shouldBe Result.Error(KaspError.UnknownColumn("boss", "name", listOf("id", "title")), 2)
        check("emp.ghost.name", 2) shouldBe Result.Unknown
    }

    test("the arity") {
        check("emp.name", 3) shouldBe Result.Error(KaspError.ArityMismatch("[emp.name]", 2, 3, "atom"), -1)
        check("emp.addr", 2) shouldBe Result.Error(KaspError.ArityMismatch("[emp.addr]", 3, 2, "atom"), -1)
        check("emp.skills", 3).shouldBeInstanceOf<Result.Error>().step shouldBe -1
    }

    // ---------------------------------------------------------------------------------------------
    // ModuleScope.root
    // ---------------------------------------------------------------------------------------------

    fun registration(m: ClassMapping, predicate: String = m.predicate) = Registration(predicate, m.columns, emptySet(), m)
    fun input(
        start: Int,
        predicate: String,
        vararg registrations: Registration,
        alias: String? = null,
        topLevel: Boolean = true,
        known: Boolean = true,
    ) = Declaration(
        Kind.INPUT, start, start, topLevel, true,
        registrations.toList(),
        roots = if (!known) null else listOfNotNull(predicate to predicate, alias?.let { it to predicate }),
    )
    fun output(start: Int, vararg registrations: Registration) = Declaration(Kind.OUTPUT, start, start, true, true, registrations.toList())
    fun scope(vararg declarations: Declaration, escapes: List<Int> = emptyList()) =
        ModuleScope(declarations.toList(), escapes, emptyList(), emptyList(), 0..200, mappings)
    val text = 100

    test("a root an input names, an alias, and a predicate an input registers a class for") {
        val s = scope(input(1, "emp", registration(emp), registration(boss), alias = "e"))
        s.root("emp", text) shouldBe Root.Mapped(emp)
        s.root("e", text) shouldBe Root.Mapped(emp)
        s.root("boss", text) shouldBe Root.Mapped(boss)
        s.root("x", text) shouldBe Root.Missing
    }

    test("the last input that names a root wins, also after the text") {
        scope(input(1, "emp", registration(emp)), input(150, "boss", registration(boss), alias = "emp")).root("emp", text) shouldBe Root.Mapped(boss)
    }

    test("a class an output registers") {
        scope(output(1, registration(boss, "chief"))).root("chief", text) shouldBe Root.Mapped(boss)
    }

    test("a schema that is no class's") {
        scope(input(1, "n", Registration("n", listOf("value"), emptySet()))).root("n", text) shouldBe Root.NotMapped
    }

    test("not certain: an open scope, an alias in a branch, an alias not known, two classes with the same columns") {
        scope(input(1, "emp", registration(emp)), escapes = listOf(5)).root("emp", text) shouldBe Root.Unknown
        scope(input(1, "emp", registration(emp)), input(2, "boss", registration(boss), alias = "emp", topLevel = false)).root("emp", text) shouldBe Root.Unknown
        scope(input(1, "emp", registration(emp)), input(2, "boss", registration(boss), known = false)).root("emp", text) shouldBe Root.Unknown
        val twin = ClassMapping(cls("Twin"), "boss", listOf("id", "title"), listOf(0), true, listOf(Field.Basic("id", 0), Field.Basic("title", 1)))
        scope(input(1, "boss", registration(twin), topLevel = false), input(2, "boss", registration(boss))).root("boss", text) shouldBe Root.Unknown
        scope(input(1, "boss", registration(twin), topLevel = false), input(2, "boss", registration(boss), alias = "b")).root("b", text) shouldBe Root.Unknown
        scope(input(1, "boss", registration(twin)), input(2, "boss", registration(boss), alias = "b")).root("b", text) shouldBe Root.Mapped(twin)
    }
})
