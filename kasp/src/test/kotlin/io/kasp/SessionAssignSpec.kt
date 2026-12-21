package io.kasp

import arrow.core.raise.either
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf

/**
 * Values assigned to external atoms in a session ([AspSession.assign], docs/multi-shot.md). Where clingo's program
 * parts mean the same as solving from scratch, the answer sets were compared with those of `assign_external` in
 * clingo 5.6.2. `SessionDifferentialSpec` has the random programs.
 */
internal class SessionAssignSpec : FunSpec({

    fun AspSession.all(assuming: String = "", options: SolveOptions = SolveOptions()): List<String> =
        kasp { solve(assuming, options) }.use { answers -> answers.map { it.toString() }.toList() }.sorted()

    fun AspSession.set(atom: String, value: Boolean?): AspSession = also { kasp { it.assign(atom, value) } }

    /** That [atom] cannot be assigned, and that trying it changes nothing. */
    fun AspSession.refuses(atom: String) {
        val before = all()
        val error = either { assign(atom, true) }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
        withClue(atom) { error.message shouldContain "to an external atom" }
        all() shouldBe before
    }

    test("the declaration gives the value until one is assigned, which stays until the next") {
        for ((declared, first) in listOf(
            "" to listOf("", "c"), "[false]" to listOf("", "c"), "[true]" to listOf("a", "a b c"), "[free]" to listOf("", "a", "a b c", "c"),
        )) {
            val session = kasp { Kasp.session("#external a. $declared {c}. b :- a, c.") }
            repeat(2) { session.all() shouldBe first }
            repeat(2) { session.set("a", true).all() shouldBe listOf("a", "a b c") }
            session.all("not c") shouldBe listOf("a")
            session.all() shouldBe listOf("a", "a b c")
            session.set("a", false).all() shouldBe listOf("", "c")
            session.set("a", null).all() shouldBe listOf("", "a", "a b c", "c")
        }
        // Of several declarations, the first gives the value.
        kasp { Kasp.session("#external a. [true] #external a.") }.all() shouldBe listOf("a")
        kasp { Kasp.session("#external a. #external a. [true]") }.all() shouldBe listOf("")
    }

    test("a value gives support, an assumption does not, and both must hold") {
        val session = kasp { Kasp.session("#external a. {b}. :- not b, not a.") }
        session.all("a").shouldBeEmpty()
        session.set("a", true).all("a") shouldBe listOf("a", "a b")
        session.all("not a").shouldBeEmpty()
        kasp { session.isSatisfiable("not b") } shouldBe true
        session.set("a", null).all("a") shouldBe listOf("a", "a b")
        session.all("not a") shouldBe listOf("b")
        // As a constraint, that is, not only for the atoms that rules mention.
        session.set("a", false)
        kasp { session.add(":- b.") }
        session.all().shouldBeEmpty()
        session.set("a", true).all() shouldBe listOf("a")
    }

    test("an atom that is not external cannot be assigned") {
        val session = kasp { Kasp.session("#external a(X) : d(X), not e(X). d(1..4). e(2). a(3) :- c. {c; f}. #external f. [true] #external r. [true] #external r. [release] {t} :- t. #external t.") }
        kasp { session.add("#show a/1. #show c/0. #show f/0. #show t/0.") }
        session.all() shouldBe listOf("", "a(3) c", "a(3) c f", "f")
        // Unknown, not declared, its condition is false, defined by a rule, by a choice, a fact, released.
        listOf("x", "a(7)", "a(2)", "a(3)", "c", "f", "d(1)", "r").forEach { session.refuses(it) }
        listOf("a(X)", "a(1..2)", "a(1/0)", "1 < 2", "not a(1)", "a(1), a(4)", "", "not not a(1)", "a(1).", "a(1;4)").forEach { text ->
            withClue(text) { either { session.assign(text, true) }.isLeft() shouldBe true }
        }
        session.set("a(1)", true).set("t", true).all("not c, not f") shouldBe listOf("a(1) t")
    }

    test("the body of a choice with bounds counts as an atom of its own also for a declaration with the value false") {
        // clingo: `1 {a} :- a.` defines a (issue #34), so that its value is void; `{a} :- a.` and `2 {a} :- a.` do not.
        kasp { Kasp.session("#external a. 1 {a} :- a.") }.refuses("a")
        kasp { Kasp.session("#external a. {a} :- a.") }.set("a", true).all() shouldBe listOf("a")
        kasp { Kasp.session("#external a. a :- not a.") }.run {
            all().shouldBeEmpty()
            set("a", true).all() shouldBe listOf("a")
        }
    }

    test("an atom that an addition defines: the rule decides, until its body is false") {
        val session = kasp { Kasp.session("#external a. {c}.") }.set("a", true)
        session.all() shouldBe listOf("a", "a c")
        kasp { session.add("a :- c, not d.") }
        session.all() shouldBe listOf("", "a c")
        session.refuses("a")
        // Nothing is left of the rule: the atom is external again, with the value it had.
        kasp { session.add("d.") }
        session.all() shouldBe listOf("a c d", "a d")
        kasp { session.add { facts(Atom("a")) } }
        session.all("a") shouldBe listOf("a c d", "a d")
        session.refuses("a")
    }

    test("declarations after an assignment: the assigned value stays, for the atoms that are still external") {
        val session = kasp { Kasp.session("{b}. #external a : not c. {d} :- a. e :- a.") }.set("a", false)
        kasp { session.add("#external a. [true] #external f(X) : g(X). [true] g(1..2).") }
        session.all("not b") shouldBe listOf("f(1) f(2) g(1) g(2)")
        session.set("f(2)", false).set("a", true).all("not b, not d") shouldBe listOf("a e f(1) g(1) g(2)")
        kasp { session.add("g(3).") }
        session.all("not b, not d") shouldBe listOf("a e f(1) f(3) g(1) g(2) g(3)")
        // The first declaration no longer selects a; the second still does.
        kasp { session.add("c.") }
        session.all("not b, not d") shouldBe listOf("a c e f(1) f(3) g(1) g(2) g(3)")
        kasp { session.add("#external a. [release]") }
        session.all("not b") shouldBe listOf("c f(1) f(3) g(1) g(2) g(3)")
        session.refuses("a")
    }

    test("constants, arithmetic, named notation, terms and classical negation") {
        val session = kasp {
            aspModule {
                schema("open", "gate", "day")
                +"#const last = 3. day(1..last). #external open(G,D) : D = 1..last, G = 1..2. #external -shut. {shut}. #show open/2. #show shut/0. #show -shut/0."
            }.session()
        }
        session.set("open(1,last)", true).set("open(day: last-2, gate: 4/2)", true)
        session.all("not shut") shouldBe listOf("open(1,3) open(2,1)")
        listOf("open(gate: 1)", "open(1,_)", "[open.day](1,2)").forEach { session.refuses(it) }
        either { session.assign("open(1)", true) }.shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
        either { session.assign("open(day: 1, hour: 2)", true) }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownColumn>()
        // Terms are taken as they are.
        kasp { session.assign(Atom("open", Term.Num(1), Term.Num(3)), false) }
        either { session.assign(Atom("open", Term.Num(1), Term.Sym("last")), true) }.shouldBeLeft().shouldBeInstanceOf<KaspError.ConversionError>()
        session.all() shouldBe listOf("open(2,1)", "open(2,1) shut")
        session.set("-shut", true).all() shouldBe listOf("-shut open(2,1)")
        session.all("shut").shouldBeEmpty()
    }

    test("the solver and the ground program are kept, and answer sets of earlier calls stay valid") {
        val session = kasp { Kasp.session("p(1..7). { in(P,H) : H = 1..6 } = 1 :- p(P). :- free, in(P,H), in(R,H), P < R. #external free. [true]") }
        fun conflicts(): Long {
            val monitor = SolveMonitor()
            kasp { session.solve(options = SolveOptions(models = 1, monitor = monitor)).any() } shouldBe false
            return monitor.statistics().getOrNull()!!.conflicts
        }
        (conflicts() > 100) shouldBe true
        kasp { session.set("free", false).isSatisfiable() } shouldBe true
        session.set("free", true).hasEngine shouldBe true
        conflicts() shouldBeLessThan 10
        kasp { session.add(":- free, in(1,1).") }
        conflicts() shouldBeLessThan 10

        // An external atom of an addition that the solver goes on with.
        kasp { session.add("#external e. [true] f :- e, free.") }
        session.hasEngine shouldBe true
        kasp { session.set("e", false).set("free", null).isSatisfiable("not e, not free") } shouldBe true
        session.hasEngine shouldBe true
        kasp { session.set("e", true).isSatisfiable("not e") } shouldBe false

        // One answer set read, none read, and another value at the time of each.
        val gates = kasp { Kasp.session("#external a. {b}. c :- a, b.") }
        val begun = kasp { gates.solve() }.iterator()
        val found = arrayListOf(begun.next().toString())
        val unread = kasp { gates.solve("b") }
        gates.set("a", true)
        val later = kasp { gates.solve() }.iterator()
        val foundLater = arrayListOf(later.next().toString())
        gates.set("a", false)
        begun.forEach { found += it.toString() }
        later.forEach { foundLater += it.toString() }
        found shouldContainExactlyInAnyOrder listOf("", "b")
        foundLater shouldContainExactlyInAnyOrder listOf("a", "a b c")
        unread.map { it.toString() }.toList() shouldBe listOf("b")
        gates.all() shouldBe listOf("", "b")
    }

    test("an addition with an error leaves the values as they were") {
        val session = kasp { Kasp.session("#external a. {b}.") }.set("a", true)
        either { session.add("#external a. [release] c(X) :- not a.") }.isLeft() shouldBe true
        session.all() shouldBe listOf("a", "a b")
        session.set("a", null)
        either { session.add("a. :~ b. [x@1]") }.isLeft() shouldBe true
        session.all() shouldBe listOf("", "a", "a b", "b")
    }

    test("weak constraints and several threads") {
        val session = kasp { Kasp.session("#external shut(X) : X = 1..3. { take(X) : X = 1..3 } = 1. :- take(X), shut(X). :~ take(X). [X@1] #show take/1.") }
        fun optimum(options: SolveOptions) = kasp { session.solve(options = options) }.use { answers -> answers.map { it.toString() to it.cost.map(Cost::value) }.toList() }
        for (strategy in OptimizationStrategy.entries) for (threads in 1..2) {
            val options = SolveOptions(optimizationStrategy = strategy, threads = threads)
            session.set("shut(1)", false).set("shut(2)", false)
            optimum(options) shouldBe listOf("take(1)" to listOf(1L))
            session.set("shut(1)", true)
            optimum(options) shouldBe listOf("take(2)" to listOf(2L))
            session.set("shut(2)", true)
            optimum(options) shouldBe listOf("take(3)" to listOf(3L))
            session.set("shut(1)", null)
            optimum(options) shouldBe listOf("take(1)" to listOf(1L))
        }
        session.set("shut(1)", false).all(options = SolveOptions(threads = 3, optimization = Optimization.IGNORE)) shouldBe listOf("take(1)", "take(3)")
    }
})
