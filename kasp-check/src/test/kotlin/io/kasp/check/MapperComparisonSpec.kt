package io.kasp.check

import arrow.core.raise.either
import io.kasp.KaspError
import io.kasp.TextCheck
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.ints.shouldBeLessThan
import java.io.File
import java.net.URLClassLoader
import java.nio.file.Files
import kotlin.random.Random
import kotlin.reflect.KType

/**
 * kasp-check computes the columns of mapped classes itself, from the compiler's view of them, because kasp's
 * `Mapper` reads classes with kotlin-reflect, which the compiler does not have. This test holds the two together:
 * classes are compiled with the plug-in, which writes the schemas it computes for each `input` and `output` (a
 * test hook, the system property `kasp.check.dumpSchemas`), and kasp then collects the schemas of the same
 * declarations from the compiled classes. Where the plug-in knows the schemas, kasp must collect exactly those
 * (or fail on conflicting arities among them); where the plug-in says the mapping fails, kasp must fail with a
 * `MappingError`; where it does not know, nothing is compared, but most of the corpus must be known.
 */
class MapperComparisonSpec : FunSpec({
    val seed = 18L + (System.getProperty("kasp.fuzz.seedOffset")?.toLong() ?: 0L)
    val worlds = 60 * (System.getProperty("kasp.fuzz.factor")?.toInt() ?: 1)

    test("the plug-in's schemas and navigation are kasp's: a corpus of mapped classes and $worlds random sets of classes") {
        val random = Random(seed)
        val generated = (0 until worlds).map { k -> World(random, k) }
        val sources = mapOf("Corpus.kt" to CORPUS) + generated.associate { w -> "World${w.k}.kt" to w.source() }
        System.getProperty("kasp.fuzz.dumpDir")?.let { d -> sources.forEach { (name, text) -> File(d, name).writeText(text) } }
        val result = compare(sources, CORPUS_NAVIGATIONS + generated.flatMap { it.navigations })
        println("mapper comparison: ${result.known} known, ${result.fails} certain to fail, ${result.unknown} unknown (${result.reasons}); failures: ${result.failures}")
        result.wrong.shouldBeEmpty()
        // Both known schemas and certain failures are compared with kasp; few declarations may go unchecked.
        result.unknown shouldBeLessThan (result.known + result.fails + result.unknown) / 10
        result.known shouldBeGreaterThan 250
        result.fails shouldBeGreaterThan 100
        // A plug-in that gives up on a kind of class (say, enums) would still agree with kasp; these must be decided.
        CORPUS_KNOWN.filter { result.outcomes[it] != "known" }.map { "$it: ${result.outcomes[it]}" }.shouldBeEmpty()
        CORPUS_FAILS.filter { result.outcomes[it] != "fails" }.map { "$it: ${result.outcomes[it]}" }.shouldBeEmpty()

        // Navigation: every path the plug-in decides is decided as kasp's rewriting does; most are decided, and every
        // kind of outcome comes up.
        val nav = result.navigation
        println("navigation comparison: ${nav.counts}")
        nav.wrong.shouldBeEmpty()
        val decided = nav.counts.filterKeys { it != "unknown" && it != "unchecked" && !it.startsWith("declaration") }.values.sum()
        decided shouldBeGreaterThan 300
        (nav.counts["unknown"] ?: 0) + (nav.counts["unchecked"] ?: 0) shouldBeLessThan decided / 4
        for (kind in NAVIGATION_OUTCOMES) withClue(kind) { (nav.counts[kind] ?: 0) shouldBeGreaterThan 2 }
        CORPUS_NAVIGATIONS.filter { nav.outcomes[it.head] != it.expected }.map { "${it.text}: ${nav.outcomes[it.head]}, expected ${it.expected}" }.shouldBeEmpty()
    }
})

private class Comparison(
    val known: Int, val fails: Int, val unknown: Int, val wrong: List<String>, val reasons: Map<String, Int>, val failures: Map<String, Int>,
    /** What the plug-in said for each predicate: known, fails or unknown. */
    val outcomes: Map<String, String>,
    val navigation: NavigationComparison,
)

/**
 * A module with one declaration of [predicate] with the class [cls] (`input` of an `Iterable`, with [alias] if not
 * null, `output`, or `map`: an input of a `Map` with values of the class), and one text, [text], a rule with one
 * navigation atom in its body and a head that no other case has. [expected] is for the corpus: the outcome the
 * plug-in must give.
 */
private class NavigationCase(val predicate: String, val cls: String, val kind: String, val alias: String?, val text: String, val expected: String? = null) {
    val head: String get() = text.substringBefore(" :-")
}

/** The outcomes of the navigation comparison by kind, the plug-in's outcome by root, and the cases where it differs from kasp. */
private class NavigationComparison(val counts: Map<String, Int>, val outcomes: Map<String, String>, val wrong: List<String>)

/** The kinds of navigation outcomes, by the message kasp gives; each must come up in the comparison. */
private val NAVIGATION_OUTCOMES = listOf("fine", "unknown root", "not mapped", "not an entity", "unknown step", "past a basic value", "transient", "arity")

private fun outcomeOf(message: String?): String = when {
    message == null -> "fine"
    message.startsWith("no schema is known") -> "unknown root"
    message.endsWith("is not mapped to a class") -> "not mapped"
    message.contains("navigation must start from an entity") -> "not an entity"
    message.contains("has no column") -> "unknown step"
    message.contains("cannot navigate past a basic value") -> "past a basic value"
    message.endsWith("is transient") -> "transient"
    message.contains("is mapped with arity") -> "arity"
    else -> "other: $message"
}

/** Corpus navigation atoms whose outcome the plug-in must decide (see the corpus's classes). */
private val CORPUS_NAVIGATIONS = listOf(
    NavigationCase("n0", "corpus.Employee", "input", null, "h0 :- [n0.skills](E, S).", "fine"), // skills: the association hasSkill to Skill
    NavigationCase("n1", "corpus.Employee", "input", null, "h1 :- [n1.hasSkill.isCrucial](E, C).", "fine"),
    NavigationCase("n2", "corpus.Employee", "input", null, "h2 :- [n1.skills](E, S).", "unknown root"),
    NavigationCase("n3", "corpus.Employee", "input", "e3", "h3 :- [e3.name.first](E, F).", "past a basic value"),
    NavigationCase("n4", "corpus.Shift", "input", null, "h4 :- [n4.needed](S, K, N).", "fine"), // a map from Skill to Int
    NavigationCase("n5", "corpus.Team", "input", null, "h5 :- [n5.lead.fullName](T, N).", "unknown step"), // lead: a Collection<Emp>, whose property is name (column fullName)
    NavigationCase("n6", "corpus.Emp", "input", null, "h6 :- [n6.note](E, N).", "transient"),
    NavigationCase("n7", "corpus.Address", "input", null, "h7 :- [n7.city](A, C).", "not an entity"),
    NavigationCase("n8", "corpus.Values", "input", null, "h8 :- [n8.byName](V, N, C, Z).", "fine"), // a map to an embedded Address
    NavigationCase("n9", "corpus.Composite", "input", null, "h9 :- [n9.key](C, K).", "arity"), // the key is embedded: two columns
    NavigationCase("n10", "corpus.Tagged", "output", null, "h10 :- [n10.friends.tags](T, G).", "fine"), // from a Tagged to the tags of its friends
    NavigationCase("n11", "corpus.Ref", "input", null, "h11 :- [n11.target.value](R, V).", "not an entity"),
    NavigationCase("n12", "corpus.Address", "map", null, "h12 :- [n12.city](A, C).", "not mapped"),
    NavigationCase("n14", "corpus.Team", "input", null, "h14 :- [n14.lead.name](T, N).", "fine"),
    NavigationCase("n13", "corpus.Employee", "input", null, "h13 :- [skill.isCrucial](S, C).", "fine"), // Employee registers Skill
)

/** Declarations of the corpus whose schemas the plug-in must know: basic values, enums, embedded values, entities, references, associations, codecs, annotations on every target, maps, arrays, outputs. */
private val CORPUS_KNOWN = listOf(0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 26, 27, 28, 29, 30, 31, 32, 34, 35, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52).map { "c$it" }

/** Declarations of the corpus that kasp cannot map, which the plug-in must know: a plain parameter, collections without an association, nested collections, a cycle, an interface, a type parameter, a map to a list. */
private val CORPUS_FAILS = listOf(12, 14, 15, 16, 17, 18, 20, 44).map { "c$it" }

/**
 * Compiles [sources], each of which declares `val types: Map<String, Pair<String, KType>>` (a predicate to
 * `input` or `output` and the type that declaration passes to kasp) next to the modules that declare them.
 */
private fun compare(sources: Map<String, String>, navigations: List<NavigationCase>): Comparison {
    val dir = Files.createTempDirectory("kasp-mapper").toFile()
    try {
        val dump = File(dir, "dump.txt")
        val navigationDump = File(dir, "navigation.txt")
        val out = File(dir, "classes")
        System.setProperty("kasp.check.dumpSchemas", dump.path)
        System.setProperty("kasp.check.dumpNavigation", navigationDump.path)
        val navigationSource = "Navigation.kt" to navigationSource(navigations)
        val diagnostics = try {
            Compiler.compile(sources + navigationSource, listOf("-P", "plugin:io.kasp.check:severity=warning"), output = out)
        } finally {
            System.clearProperty("kasp.check.dumpSchemas")
            System.clearProperty("kasp.check.dumpNavigation")
        }
        val errors = diagnostics.filter { it.isError }
        check(errors.isEmpty()) { errors.joinToString("\n") }
        val dumped = dump.readLines().map { it.split('\t') }.associate { it[0] to (it[1] to it.getOrElse(2) { "" }) }
        val loader = URLClassLoader(arrayOf(out.toURI().toURL()), MapperComparisonSpec::class.java.classLoader)
        val wrong = ArrayList<String>()
        var known = 0
        var fails = 0
        var unknown = 0
        val reasons = HashMap<String, Int>()
        val failures = HashMap<String, Int>()
        for (name in sources.keys) {
            val facade = loader.loadClass(name.removeSuffix(".kt").let { packageOf(sources.getValue(name)) + "." + it + "Kt" })
            @Suppress("UNCHECKED_CAST")
            val types = facade.getMethod("getTypes").invoke(null) as Map<String, Pair<String, KType>>
            for ((predicate, declaration) in types) {
                val (kind, type) = declaration
                val (outcome, detail) = dumped[predicate] ?: run {
                    wrong += "$predicate: the plug-in wrote nothing"
                    continue
                }
                val actual = try {
                    val declared: List<Pair<String, KType>> = listOf(predicate to type)
                    either<KaspError, Map<String, Pair<List<String>, Set<Int>>>> {
                        TextCheck.schemas(if (kind == "input") declared else emptyList(), if (kind == "output") declared else emptyList())
                    }
                } catch (e: Throwable) {
                    if (e is VirtualMachineError && e !is StackOverflowError) throw e
                    null
                }
                fun mismatch(why: String) {
                    wrong += "$predicate ($kind $type): plug-in $outcome $detail, kasp ${actual?.fold({ it.message }, { it }) ?: "threw"}: $why"
                }
                when (outcome) {
                    "known" -> {
                        known++
                        val registrations = detail.split(';').filter { it.isNotEmpty() }.map { r ->
                            val (p, rest) = r.split(':', limit = 2)
                            val (columns, generated) = rest.split('|')
                            Triple(p, columns.split(',').filter { it.isNotEmpty() }, generated.split(',').filter { it.isNotEmpty() }.map { it.toInt() }.toSet())
                        }
                        val first = LinkedHashMap<String, Pair<List<String>, Set<Int>>>()
                        var conflict = false
                        for ((p, columns, generated) in registrations) {
                            val existing = first.getOrPut(p) { columns to generated }
                            if (existing.first.size != columns.size) conflict = true
                        }
                        when {
                            actual == null -> mismatch("kasp threw")
                            conflict -> if (actual.leftOrNull() !is KaspError.ArityMismatch) mismatch("expected conflicting mappings")
                            actual.getOrNull() != first -> mismatch("different schemas: $first")
                        }
                    }
                    "fails" -> {
                        fails++
                        failures.merge(Regex("'[^']*'|w\\d+\\.C\\d+|corpus\\.\\w+").replace(detail, "_").take(70), 1, Int::plus)
                        if (actual?.leftOrNull() !is KaspError.MappingError) mismatch("expected a MappingError")
                    }
                    else -> {
                        unknown++
                        reasons.merge(Regex("w\\d+[./]C\\d+|corpus[./]\\w+").replace(detail, "_").take(90), 1, Int::plus)
                    }
                }
            }
        }
        val navigation = compareNavigation(navigations, if (navigationDump.exists()) navigationDump.readLines() else emptyList(), loader, dumped.mapValues { it.value.first })
        return Comparison(known, fails, unknown, wrong, reasons, failures, dumped.mapValues { it.value.first }, navigation)
    } finally {
        dir.deleteRecursively()
    }
}

/**
 * The navigation cases as Kotlin: each a module in a closed scope (solved where it is made, so that the plug-in checks
 * its navigation), and `navigationTypes`, the type that each declaration passes to kasp. The classes are those of the
 * corpus and the worlds, by their package.
 */
private fun navigationSource(cases: List<NavigationCase>): String = buildString {
    appendLine("package navigation")
    appendLine("import io.kasp.aspModule")
    appendLine("import io.kasp.kasp")
    appendLine("import kotlin.reflect.KType")
    appendLine("import kotlin.reflect.typeOf")
    val types = ArrayList<String>()
    for ((i, c) in cases.withIndex()) {
        val cls = c.cls
        val declaration = when (c.kind) {
            "output" -> "output<$cls>(\"${c.predicate}\")"
            "map" -> "input(\"${c.predicate}\", emptyMap<String, $cls>())"
            else -> "input(\"${c.predicate}\", emptyList<$cls>()${c.alias?.let { ", alias = \"$it\"" } ?: ""})"
        }
        appendLine("fun nav$i() = kasp { aspModule { $declaration; +\"${c.text}\" }.program() }")
        val type = when (c.kind) {
            "output" -> "typeOf<$cls>()"
            "map" -> "typeOf<Map<String, $cls>>()"
            else -> "typeOf<Iterable<$cls>>()"
        }
        types += "\"${c.predicate}\" to $type"
    }
    // In parts: one initializer with all of them exceeds the JVM's method size at a few hundred worlds.
    val parts = types.chunked(200)
    for ((k, part) in parts.withIndex()) appendLine("private fun navigationTypes$k(): List<Pair<String, KType>> = listOf(${part.joinToString(",\n    ")})")
    appendLine("val navigationTypes: Map<String, KType> = listOf(${parts.indices.joinToString { "navigationTypes$it()" }}).flatten().toMap()")
}

/**
 * Compares what the plug-in made of each navigation atom ([dump]: the statement, then `fine`, `unknown` or `error` and
 * kasp's message) with the error kasp's own rewriting raises for the same module.
 */
private fun compareNavigation(cases: List<NavigationCase>, dump: List<String>, loader: ClassLoader, declarations: Map<String, String>): NavigationComparison {
    val verdicts = dump.map { it.split('\t') }.associate { it[0] to it.drop(1) }
    val facade = loader.loadClass("navigation.NavigationKt")
    @Suppress("UNCHECKED_CAST")
    val types = facade.getMethod("getNavigationTypes").invoke(null) as Map<String, KType>
    val counts = HashMap<String, Int>()
    val outcomes = HashMap<String, String>()
    val wrong = ArrayList<String>()
    for (c in cases) {
        val type = types.getValue(c.predicate)
        val error = try {
            when (c.kind) {
                "output" -> TextCheck.rewriteError(emptyList(), listOf(c.predicate to type), c.text)
                else -> TextCheck.rewriteError(listOf(Triple(c.predicate, type, c.alias)), emptyList(), c.text)
            }
        } catch (e: Throwable) {
            if (e is VirtualMachineError && e !is StackOverflowError) throw e
            KaspError.GroundingError("kasp threw $e")
        }
        val verdict = verdicts[c.text]
        val outcome = when (verdict?.first()) {
            null -> "unchecked"
            // The declaration itself: kasp cannot map it (and fails), or the plug-in does not know its schemas.
            "unknown" -> if (declarations[c.predicate] == "known") "unknown" else "declaration ${declarations[c.predicate]}"
            "fine" -> {
                if (error != null) wrong += "${c.text} (${c.kind} ${c.cls} ${c.alias ?: ""}): plug-in fine, kasp ${error.message}"
                "fine"
            }
            else -> {
                val message = verdict[1]
                if (error?.message != message) wrong += "${c.text} (${c.kind} ${c.cls} ${c.alias ?: ""}): plug-in $message, kasp ${error?.message}"
                outcomeOf(message)
            }
        }
        counts.merge(outcome, 1, Int::plus)
        outcomes[c.head] = outcome
    }
    return NavigationComparison(counts, outcomes, wrong)
}

private fun packageOf(source: String): String = Regex("^package (\\S+)", RegexOption.MULTILINE).find(source)!!.groupValues[1]

private const val IMPORTS = """
import io.kasp.aspModule
import io.kasp.relation
import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspColumn
import io.kasp.mapping.AspId
import io.kasp.mapping.AspPredicate
import io.kasp.mapping.AspTransient
import io.kasp.syntax.Term
import jakarta.persistence.CollectionTable
import jakarta.persistence.Column
import jakarta.persistence.ElementCollection
import jakarta.persistence.EmbeddedId
import jakarta.persistence.Entity
import jakarta.persistence.Id
import jakarta.persistence.JoinTable
import jakarta.persistence.ManyToMany
import jakarta.persistence.OneToMany
import jakarta.persistence.Table
import jakarta.persistence.Transient
import java.math.BigDecimal
import java.time.LocalDate
import java.util.UUID
import kotlin.reflect.KType
import kotlin.reflect.typeOf
"""

/** Hand-made classes: every rule of `Mapper`, its failures, and what the plug-in does not read. */
private val CORPUS = """
package corpus
$IMPORTS

const val COLUMN = "constantColumn"

enum class Gender { F, M }
data class Address(val city: String, val zip: Int)
data class Person(val name: String, val age: Int?, val address: Address)
data class Human(val name: String, val gender: Gender, val height: Int = 0)
@AspPredicate("staff") data class Emp(@AspId val id: Int, @AspColumn("fullName") val name: String, @AspTransient val note: String = "")
data class Assign(val emp: Emp, val day: LocalDate)
data class Key(val a: String, val b: Int)
data class Composite(@AspId val key: Key, val value: Double)
data class Ref(val target: Composite, val n: Long)
@Entity data class Skill(@Id val name: String, val isCrucial: Boolean)
@Entity(name = "worker") data class Employee(@Id val id: Int, val name: String, @OneToMany @JoinTable(name = "hasSkill") val skills: Set<Skill>)
@Table(name = "shifts") data class Shift(@field:Id val id: Int, @get:Column(name = "at") val date: LocalDate, @ElementCollection @CollectionTable(name = "needs") val needed: Map<Skill, Int>)
data class Team(@AspId val name: String, @AspAssociation val members: List<Human>, @AspAssociation("leads") val lead: Collection<Emp>)
data class Tagged(@AspId val id: UUID, @AspAssociation val tags: Set<String>, @ManyToMany val friends: Set<Tagged>)
data class Money(val amount: BigDecimal, val term: Term, val sym: Term.Sym)
typealias Tags = Set<String>
typealias Zip = Int
data class Aliased(val zip: Zip, @AspAssociation val tags: Tags, @AspId val id: Int)
class Plain(val a: String, b: Int)
class PlainTransient(val a: String, @AspTransient b: Int = 0)
data class Unannotated(val tags: List<String>)
data class NotEntity(@AspAssociation val tags: List<String>)
data class Nested(@AspId val id: Int, @AspAssociation val lists: List<List<String>>)
data class Cycle(val next: Cycle2)
data class Cycle2(val back: Cycle)
interface Shape { val name: String }
abstract class Base(open val id: Int)
data class Derived(override val id: Int, val extra: String) : Base(id)
class Generic<T>(val value: T, val n: Int)
class GenericOk<T>(val n: Int)
data class Holder(val pair: Pair<String, Int>)
sealed class Animal(val name: String)
class Dog(name: String, val barks: Boolean) : Animal(name)
data class Values(@AspId val id: Int, @AspAssociation val byName: Map<String, Address>, @AspAssociation val refs: Map<Emp, Gender>)
object Singleton
data class Nullable(val a: String?, val addr: Address?, val emp: Emp?)
data class Annotated(@param:AspColumn("p") @property:AspColumn("q") val x: Int)
data class FieldId(@field:AspId val id: Int, val v: String)
data class GetterColumn(@get:Column(name = "g") val x: Int, @Column val y: Int, @Column(name = "") val z: Int, @AspColumn(COLUMN) val w: Int)
@Entity data class EmbId(@EmbeddedId val key: Key, val v: Int)
data class EntityKeyRef(@AspId val emp: Emp, val n: Int)
data class RefToEntityKeyRef(val r: EntityKeyRef)
data class Empty(@AspTransient val x: Int = 0)
data class JavaTime(val at: java.time.Instant, val t: java.time.LocalTime, val u: java.net.URI, val b: java.math.BigInteger)
class Money2(v: String) : java.math.BigDecimal(v) { override fun toShort(): Short = toInt().toShort(); override fun toByte(): Byte = toInt().toByte() }
data class UsesMoney2(val m: Money2)
data class WithInterface(val s: Shape)
@JvmInline value class Wrapped(val v: Int)
data class UsesWrapped(val w: Wrapped)

fun d0() = aspModule { input("c0", emptyList<Person>()) }
fun d1() = aspModule { input("c1", emptyList<Human>()) }
fun d2() = aspModule { input("c2", emptyList<Emp>()) }
fun d3() = aspModule { input("c3", emptyList<Assign>()) }
fun d4() = aspModule { input("c4", emptyList<Composite>()) }
fun d5() = aspModule { input("c5", emptyList<Ref>()) }
fun d6() = aspModule { input("c6", emptyList<Employee>()) }
fun d7() = aspModule { input("c7", emptyList<Shift>()) }
fun d8() = aspModule { input("c8", emptyList<Team>()) }
fun d9() = aspModule { input("c9", emptyList<Tagged>()) }
fun d10() = aspModule { input("c10", emptyList<Money>()) }
fun d11() = aspModule { input("c11", emptyList<Aliased>()) }
fun d12() = aspModule { input("c12", emptyList<Plain>()) }
fun d13() = aspModule { input("c13", emptyList<PlainTransient>()) }
fun d14() = aspModule { input("c14", emptyList<Unannotated>()) }
fun d15() = aspModule { input("c15", emptyList<NotEntity>()) }
fun d16() = aspModule { input("c16", emptyList<Nested>()) }
fun d17() = aspModule { input("c17", emptyList<Cycle>()) }
fun d18() = aspModule { input("c18", emptyList<Shape>()) }
fun d19() = aspModule { input("c19", emptyList<Derived>()) }
fun d20() = aspModule { input("c20", emptyList<Generic<String>>()) }
fun d21() = aspModule { input("c21", emptyList<GenericOk<String>>()) }
fun d22() = aspModule { input("c22", emptyList<Holder>()) }
fun d23() = aspModule { input("c23", emptyList<Dog>()) }
fun d24() = aspModule { input("c24", emptyList<Values>()) }
fun d25() = aspModule { input("c25", listOf(Singleton)) }
fun d26() = aspModule { input("c26", emptyList<Nullable>()) }
fun d27() = aspModule { input("c27", emptyList<Annotated>()) }
fun d28() = aspModule { input("c28", emptyList<FieldId>()) }
fun d29() = aspModule { input("c29", emptyList<GetterColumn>()) }
fun d30() = aspModule { input("c30", emptyList<EmbId>()) }
fun d31() = aspModule { input("c31", emptyList<EntityKeyRef>()) }
fun d32() = aspModule { input("c32", emptyList<RefToEntityKeyRef>()) }
fun d33() = aspModule { input("c33", emptyList<Empty>()) }
fun d34() = aspModule { input("c34", emptyList<JavaTime>()) }
fun d35() = aspModule { input("c35", emptyList<UsesMoney2>()) }
fun d36() = aspModule { input("c36", emptyList<WithInterface>()) }
fun d37() = aspModule { input("c37", emptyList<UsesWrapped>()) }
fun d39() = aspModule { input("c39", emptyList<String>()) }
fun d40() = aspModule { input("c40", emptyList<Gender>()) }
fun d41() = aspModule { input("c41", emptyList<List<Address>>()) }
fun d42() = aspModule { input("c42", emptyMap<String, Address>()) }
fun d43() = aspModule { input("c43", emptyMap<Emp, Int>()) }
fun d44() = aspModule { input("c44", emptyMap<Gender, List<String>>()) }
fun d45() = aspModule { input("c45", Address("Oslo", 150)) }
fun d46() = aspModule { input("c46", arrayOf(Address("Oslo", 150))) }
fun d47() = aspModule { input("c47", intArrayOf(1)) }
fun d48() = aspModule { input("c48", emptyList<Money2>()) }
fun d49() = aspModule { input("c49", emptyMap<Key, Composite>()) }
fun d50() = aspModule { output<Emp>("c50") }
fun d51() = aspModule { output(relation<Shift>("c51")) }
fun d52() = aspModule { output<Gender>("c52") }
fun d53() = aspModule { input("c53", emptyList<Pair<String, Int>>()) }
fun d54() = aspModule { input("c54", emptyList<Term>()) }

val types: Map<String, Pair<String, KType>> = mapOf(
    "c0" to ("input" to typeOf<Iterable<Person>>()),
    "c1" to ("input" to typeOf<Iterable<Human>>()),
    "c2" to ("input" to typeOf<Iterable<Emp>>()),
    "c3" to ("input" to typeOf<Iterable<Assign>>()),
    "c4" to ("input" to typeOf<Iterable<Composite>>()),
    "c5" to ("input" to typeOf<Iterable<Ref>>()),
    "c6" to ("input" to typeOf<Iterable<Employee>>()),
    "c7" to ("input" to typeOf<Iterable<Shift>>()),
    "c8" to ("input" to typeOf<Iterable<Team>>()),
    "c9" to ("input" to typeOf<Iterable<Tagged>>()),
    "c10" to ("input" to typeOf<Iterable<Money>>()),
    "c11" to ("input" to typeOf<Iterable<Aliased>>()),
    "c12" to ("input" to typeOf<Iterable<Plain>>()),
    "c13" to ("input" to typeOf<Iterable<PlainTransient>>()),
    "c14" to ("input" to typeOf<Iterable<Unannotated>>()),
    "c15" to ("input" to typeOf<Iterable<NotEntity>>()),
    "c16" to ("input" to typeOf<Iterable<Nested>>()),
    "c17" to ("input" to typeOf<Iterable<Cycle>>()),
    "c18" to ("input" to typeOf<Iterable<Shape>>()),
    "c19" to ("input" to typeOf<Iterable<Derived>>()),
    "c20" to ("input" to typeOf<Iterable<Generic<String>>>()),
    "c21" to ("input" to typeOf<Iterable<GenericOk<String>>>()),
    "c22" to ("input" to typeOf<Iterable<Holder>>()),
    "c23" to ("input" to typeOf<Iterable<Dog>>()),
    "c24" to ("input" to typeOf<Iterable<Values>>()),
    "c25" to ("input" to typeOf<Iterable<Singleton>>()),
    "c26" to ("input" to typeOf<Iterable<Nullable>>()),
    "c27" to ("input" to typeOf<Iterable<Annotated>>()),
    "c28" to ("input" to typeOf<Iterable<FieldId>>()),
    "c29" to ("input" to typeOf<Iterable<GetterColumn>>()),
    "c30" to ("input" to typeOf<Iterable<EmbId>>()),
    "c31" to ("input" to typeOf<Iterable<EntityKeyRef>>()),
    "c32" to ("input" to typeOf<Iterable<RefToEntityKeyRef>>()),
    "c33" to ("input" to typeOf<Iterable<Empty>>()),
    "c34" to ("input" to typeOf<Iterable<JavaTime>>()),
    "c35" to ("input" to typeOf<Iterable<UsesMoney2>>()),
    "c36" to ("input" to typeOf<Iterable<WithInterface>>()),
    "c37" to ("input" to typeOf<Iterable<UsesWrapped>>()),
    "c39" to ("input" to typeOf<Iterable<String>>()),
    "c40" to ("input" to typeOf<Iterable<Gender>>()),
    "c41" to ("input" to typeOf<Iterable<List<Address>>>()),
    "c42" to ("input" to typeOf<Map<String, Address>>()),
    "c43" to ("input" to typeOf<Map<Emp, Int>>()),
    "c44" to ("input" to typeOf<Map<Gender, List<String>>>()),
    "c45" to ("input" to typeOf<Address>()),
    "c46" to ("input" to typeOf<Array<Address>>()),
    "c47" to ("input" to typeOf<IntArray>()),
    "c48" to ("input" to typeOf<Iterable<Money2>>()),
    "c49" to ("input" to typeOf<Map<Key, Composite>>()),
    "c50" to ("output" to typeOf<Emp>()),
    "c51" to ("output" to typeOf<Shift>()),
    "c52" to ("output" to typeOf<Gender>()),
    "c53" to ("input" to typeOf<Iterable<Pair<String, Int>>>()),
    "c54" to ("input" to typeOf<Iterable<Term>>()),
)
"""

/**
 * A random set of classes in package `w<k>`, each declared as an input (`Iterable` and `Map` values) and an
 * output: basic values, enums, embedded values, entities and references, collections with and without
 * association annotations, kasp's and JPA's annotations on every place kotlin-reflect reads, nullable types,
 * type aliases, type parameters and plain constructor parameters. Only valid Kotlin.
 */
private class World(private val random: Random, val k: Int) {
    private fun <T> pick(xs: List<T>): T = xs[random.nextInt(xs.size)]
    private fun chance(p: Double) = random.nextDouble() < p

    private val count = random.nextInt(2, 6)
    private val generic = (0 until count).map { chance(0.15) }
    private val interfaces = (0 until count).map { !generic[it] && chance(0.08) }

    private fun className(i: Int) = "C$i" + if (generic[i]) "<String>" else ""

    private fun basic(): String = pick(listOf("String", "Int", "Long?", "Boolean", "Double", "LocalDate", "BigDecimal", "UUID", "E", "Term", "Short", "Char"))

    /** Mostly a class declared later, so that most worlds have no cycles; sometimes any class. */
    private fun reference(i: Int): String = className(if (i + 1 < count && chance(0.85)) random.nextInt(i + 1, count) else random.nextInt(count))

    private fun element(i: Int): String = if (chance(0.6)) basic() else reference(i)

    private fun type(i: Int, genericClass: Boolean, entity: Boolean): String = when (random.nextInt(16)) {
        in 0..5 -> basic()
        in 9..12 if !entity && chance(0.7) -> basic()
        in 6..8 -> reference(i) + if (chance(0.2)) "?" else ""
        in 9..10 -> "${pick(listOf("List", "Set", "Collection", "MutableList"))}<${element(i)}>"
        11 -> "Map<${element(i)}, ${element(i)}>"
        12 -> "Tags"
        13 -> if (genericClass) "T" else "Zip"
        14 -> pick(listOf("Array<String>", "List<List<String>>", "Pair<String, Int>", "Any", "List<*>"))
        else -> basic()
    }

    private val kaspAnnotations = listOf("AspId", "AspColumn(\"n%d\")", "AspTransient", "AspAssociation", "AspAssociation(\"a%d\")")
    private val jpaAnnotations = listOf(
        "Id", "EmbeddedId", "Column(name = \"c%d\")", "Column", "Transient", "OneToMany", "ManyToMany", "ElementCollection",
        "JoinTable(name = \"j%d\")", "CollectionTable(name = \"t%d\")",
    )
    private val ids = listOf("AspId", "Id", "EmbeddedId")
    private val associations = listOf("AspAssociation", "AspAssociation(\"a%d\")", "OneToMany", "ManyToMany", "ElementCollection")

    private fun target(annotation: String, kind: String): String = when {
        kind == "" -> pick(listOf("", "param:"))
        annotation.startsWith("Asp") -> pick(listOf("", "", "param:", "property:", "field:"))
        else -> pick(listOf("", "field:", "get:"))
    }

    private fun parameter(i: Int, j: Int, dataClass: Boolean, genericClass: Boolean, entity: Boolean): String {
        val kind = if (dataClass || j == 0 && entity || chance(0.93)) pick(listOf("val", "val", "var")) else ""
        val type = type(i, genericClass, entity)
        val chosen = ArrayList<String>()
        if (j == 0 && entity) chosen += pick(ids)
        val collection = type.startsWith("List") || type.startsWith("Set") || type.startsWith("Collection") || type.startsWith("MutableList") ||
            type.startsWith("Map") || type == "Tags"
        if (collection && kind != "" && chance(0.8)) chosen += pick(associations)
        repeat(if (chance(0.7)) 0 else random.nextInt(1, 3)) {
            chosen += if (kind != "" && chance(0.4)) pick(jpaAnnotations) else pick(kaspAnnotations)
        }
        val used = HashSet<String>()
        val annotations = chosen.map { it.replace("%d", "$k$i$j") }
            .filter { (kind != "" || it.startsWith("Asp")) && used.add(it.substringBefore('(')) }
            .map { "@${target(it, kind)}$it" }
        return "${annotations.joinToString(" ")} $kind p$j: $type".trim()
    }

    private fun declaration(i: Int): String {
        if (interfaces[i]) return "interface C$i { val x: Int }"
        val classAnnotation = pick(listOf("", "", "", "@AspPredicate(\"pred$k$i\")", "@Table(name = \"tab$k$i\")", "@Entity", "@Entity(name = \"ent$k$i\")", "@Table(name = \"\")"))
        val form = if (generic[i]) "class" else pick(listOf("data class", "data class", "data class", "class", "abstract class", "open class"))
        val data = form == "data class"
        val entity = chance(0.5)
        val n = if (chance(0.05) && !data) 0 else random.nextInt(1, 5)
        val parameters = (0 until n).joinToString(", ") { parameter(i, it, data, generic[i], entity) }
        return "$classAnnotation $form C$i${if (generic[i]) "<T>" else ""}($parameters)".trim()
    }

    /**
     * Navigation atoms on modules with one declaration of a class of this world: from the declaration's predicate or
     * alias, from the predicate of a class it may register, or from a name that is no root; through property names,
     * association predicates and names that are neither; with one to four arguments.
     */
    val navigations: List<NavigationCase> by lazy {
        val steps = (0 until 4).map { "p$it" } + (0 until count).flatMap { i -> (0 until 4).flatMap { j -> listOf("a$k$i$j", "j$k$i$j", "t$k$i$j") } } + "zz"
        val classRoots = (0 until count).flatMap { i -> listOf("c$i", "pred$k$i", "tab$k$i", "ent$k$i") }
        (0 until count).flatMap { i ->
            (0 until 4).map { j ->
                val predicate = "w${k}v${i}_$j"
                val kind = random.nextInt(100).let { r -> when { r < 70 -> "input"; r < 82 -> "alias"; r < 92 -> "output"; else -> "map" } }
                val alias = if (kind == "alias") "w${k}e${i}_$j" else null
                val root = when {
                    alias != null && chance(0.7) -> alias
                    chance(0.75) -> predicate
                    chance(0.6) -> pick(classRoots)
                    else -> "zz$k"
                }
                val path = listOf(root) + (0 until random.nextInt(1, 4)).map { if (it == 0 || chance(0.6)) pick(steps.take(4)) else pick(steps) }
                // Mostly two: an entity's key and one value or key, which most fine paths have.
                val arguments = (0 until if (chance(0.5)) 2 else random.nextInt(1, 5)).joinToString(", ") { "V$it" }
                NavigationCase(predicate, "w$k.${className(i)}", if (kind == "alias") "input" else kind, alias, "w${k}h${i}_$j :- [${path.joinToString(".")}]($arguments).")
            }
        }
    }

    fun source(): String = buildString {
        appendLine("package w$k")
        appendLine(IMPORTS)
        appendLine("enum class E { A, B }")
        appendLine("typealias Tags = Set<String>")
        appendLine("typealias Zip = Int")
        for (i in 0 until count) appendLine(declaration(i))
        val types = ArrayList<String>()
        for (i in 0 until count) {
            val c = className(i)
            appendLine("fun i$i() = aspModule { input(\"w${k}i$i\", emptyList<$c>()) }")
            types += "\"w${k}i$i\" to (\"input\" to typeOf<Iterable<$c>>())"
            appendLine("fun m$i() = aspModule { input(\"w${k}m$i\", emptyMap<String, $c>()) }")
            types += "\"w${k}m$i\" to (\"input\" to typeOf<Map<String, $c>>())"
            appendLine("fun o$i() = aspModule { output<$c>(\"w${k}o$i\") }")
            types += "\"w${k}o$i\" to (\"output\" to typeOf<$c>())"
        }
        appendLine("val types: Map<String, Pair<String, KType>> = mapOf(${types.joinToString(",\n    ")})")
    }
}
