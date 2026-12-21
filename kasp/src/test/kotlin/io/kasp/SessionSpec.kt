package io.kasp

import arrow.core.Option
import arrow.core.Some
import arrow.core.raise.either
import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspId
import io.kasp.syntax.Atom
import io.kasp.syntax.AtomLiteral
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeNone
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.longs.shouldBeGreaterThan
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.types.shouldBeSameInstanceAs
import java.io.File
import kotlin.time.Duration

internal data class Tool(@AspId val id: Int, val name: String)
internal class Worker(@AspId val id: Int, @AspAssociation(predicate = "owns") val tools: List<Tool>)
internal data class Loan(@AspId val id: Int, val tool: Tool)

internal class SessionSpec : FunSpec({

    fun AspSession.all(assuming: String = "", options: SolveOptions = SolveOptions()): Set<String> =
        kasp { solve(assuming, options) }.use { answers -> answers.map { it.toString() }.toList() }.also { it.toSet().size shouldBe it.size }.toSet()

    fun solverThreads() = Thread.getAllStackTraces().keys.map { it.name }.filter { Regex("kasp-\\d+-.*").matches(it) }

    val queens = """
        { q(X,Y) : Y = 1..6 } = 1 :- X = 1..6.
        :- q(X,Y), q(Z,Y), X < Z. :- q(X,Y), q(Z,W), X < Z, Z-X = |W-Y|.
    """

    test("the example in the README") {
        // README
        val session = kasp {
            aspModule {
                input("node", listOf("oslo", "voss", "bergen"))
                input("arc", listOf(Arc("oslo", "voss"), Arc("voss", "bergen")))
                +"""
                    color(red; green; blue).
                    { col(X,C) : color(C) } = 1 :- node(X).
                    :- arc(X,Y), col(X,C), col(Y,C).
                """
            }.session()
        }
        val coloring: Option<Set<Colored>> = kasp {
            // One ground program and one solver for these three questions.
            val possible = listOf("red", "green", "blue").filter { color ->
                session.isSatisfiable("col(oslo,red), col(voss,$color)")
            }
            check(possible == listOf("green", "blue"))

            session.add(":- col(bergen,red).")                      // from now on
            session.add {                                           // more objects
                input("node", listOf("molde"))
                input("arc", listOf(Arc("bergen", "molde"), Arc("molde", "oslo")))
            }
            session.first(relation<Colored>("col"), "col(oslo,red), not col(voss,blue)")
        }
        // README end
        coloring.shouldBeSome().map { "${it.node} ${it.color}" } shouldContainExactlyInAnyOrder listOf("oslo red", "voss green", "bergen blue", "molde green")

        fun code(text: String) = text.trimIndent().trim()
        val here = File("src/test/kotlin/io/kasp/SessionSpec.kt").readText().substringAfter("// README\n").substringBefore("        // README end")
        val readme = File("../README.md").readText().substringAfter("### Solving repeatedly").substringAfter("```kotlin\n").substringBefore("```")
        code(readme) shouldBe code(here)
    }

    test("assumptions hold for one call, and give no support") {
        val session = kasp { Kasp.session("{ a; b }. c :- a, not b. d :- e.") }
        session.all() shouldBe setOf("", "a c", "b", "a b")
        session.all("a") shouldBe setOf("a c", "a b")
        session.all("a, not b") shouldBe setOf("a c")
        session.all("c; not a").shouldBeEmpty()
        session.all("a, not a").shouldBeEmpty()
        session.all("d").shouldBeEmpty()
        session.all("not d, not e, not unknown(1)") shouldBe setOf("", "a c", "b", "a b")
        session.all("unknown(1)").shouldBeEmpty()
        session.all("b % a comment") shouldBe setOf("b", "a b")
        kasp { session.solve(listOf(AtomLiteral(Atom("a")), AtomLiteral(Atom("b"), negated = true))).map { it.toString() }.toList() } shouldBe listOf("a c")
        session.all() shouldBe setOf("", "a c", "b", "a b")
    }

    test("assumptions on facts, in an inconsistent program, and in one without rules") {
        val session = kasp { Kasp.session("a. { b }. -c.") }
        session.all("a") shouldBe setOf("-c a", "-c a b")
        session.all("not a").shouldBeEmpty()
        session.all("not c, -c, not b") shouldBe setOf("-c a")
        kasp { session.add(":- a.") }
        session.all().shouldBeEmpty()
        session.all("a").shouldBeEmpty()
        val empty = kasp { Kasp.session("") }
        empty.all() shouldBe setOf("")
        empty.all("a").shouldBeEmpty()
        kasp { empty.add("a.") }
        empty.all("a") shouldBe setOf("a")
    }

    test("constants, arithmetic and named notation in assumptions") {
        val session = kasp {
            aspModule {
                constant("last", 3)
                schema("at", "place", "time")
                +"#const first = 1. { at(P,T) : P = 1..2 } = 1 :- T = first..last."
            }.session(SolveOptions(constants = mapOf("first" to Term.Num(2))))
        }
        session.all().size shouldBe 4
        session.all("at(1,last), at(1,first)") shouldBe setOf("at(1,2) at(1,3)")
        session.all("at(1,last-1), not at(4/2,last)") shouldBe setOf("at(1,2) at(1,3)")
        session.all("at(time: last, place: 2), at(time: first, place: 1)") shouldBe setOf("at(1,2) at(2,3)")
        // Literals that are terms already: symbols are not constants.
        val atom = Atom("at", Term.Num(1), Term.Sym("last"))
        kasp { session.solve(listOf(AtomLiteral(atom))).toList() }.shouldBeEmpty()
    }

    test("what cannot be assumed is an error") {
        val session = kasp {
            aspModule {
                schema("p", "x", "y")
                +"{ p(1,2) }."
            }.session()
        }
        fun error(assuming: String) = either { session.solve(assuming) }.shouldBeLeft()
        for (text in listOf("p(X,2)", "p(1..2,2)", "p(1/0,2)", "p(a+1,2)", "1 < 2", "#count{ X : p(X,2) } > 0", "[p.x](1,2)", "p(x: 1)", "p(_,2)", "not p(1,_)")) {
            withClue(text) { error(text).shouldBeInstanceOf<KaspError.ConversionError>().message shouldContain "an assumption" }
        }
        for (text in listOf("p(1,2).", "p(1,2). #const n = 1", "p(1", "p(1;2)", "p(1,2) :- a", "a, ", "not not a", "#show p/2")) {
            withClue(text) { error(text).shouldBeInstanceOf<KaspError.ParseError>().line shouldBe 1 }
        }
        error("p(1)").shouldBeInstanceOf<KaspError.ArityMismatch>()
        error("p(z: 1)").shouldBeInstanceOf<KaspError.UnknownColumn>()
        session.all("p(1,2)") shouldBe setOf("p(1,2)")
    }

    test("additions that change what earlier rules mean, as if solved from scratch") {
        fun steps(vararg steps: Pair<String, Set<String>>) {
            val session = kasp { Kasp.session("") }
            for ((text, expected) in steps) {
                kasp { session.add(text) }
                withClue(text) { session.all() shouldBe expected }
            }
        }
        steps("p(X) :- q(X). q(1)." to setOf("p(1) q(1)"), "q(2)." to setOf("p(1) p(2) q(1) q(2)"))
        steps("{a}. b :- a." to setOf("", "a b"), "{c}. b :- c." to setOf("", "a b", "b c", "a b c"))
        steps("a :- not b." to setOf("a"), "b." to setOf("b"))
        steps("{q(1)}. ok :- #count{X : q(X)} <= 1." to setOf("ok", "ok q(1)"), "{q(2)}." to setOf("ok", "ok q(1)", "ok q(2)", "q(1) q(2)"))
        steps("#external b. a :- b. a :- c. {c}." to setOf("", "a c"), "b :- a." to setOf("", "a b c"))
        steps("p(n). #const n = 1." to setOf("p(1)"), "#const n = 2." to setOf("p(2)"))
        steps("{a}. b :- not a." to setOf("a", "b"), "#show b/0. -b :- a. b." to setOf("b"))
    }

    test("an addition with an error leaves the session as it was") {
        val session = kasp {
            aspModule {
                input("tool", listOf(Tool(1, "saw")))
                +"{ use(T) } :- tool(T,_). % the end"
            }.session()
        }
        val before = kasp { session.solve() }
        val iterator = before.iterator()
        val first = iterator.next().toString()
        fun error(increment: AspModule.() -> Unit) = either { session.add(increment) }.shouldBeLeft()
        fun unchanged() = session.all() shouldBe setOf("tool(1,saw)", "tool(1,saw) use(1)")
        either { session.add("a.\nb :- c") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>().line shouldBe 2
        unchanged()
        either { session.add("a. b(X) :- not c(X).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
        unchanged()
        either { session.add("a. b :- tool(1).") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
        unchanged()
        either { session.add("#const n = 7. a. :~ a. [b@1]") }.shouldBeLeft().shouldBeInstanceOf<KaspError.GroundingError>()
        unchanged()
        error {
            input("tool", listOf(Tool(2, "axe")))
            constant("n", 7)
            schema("use", "one", "two")
        }.shouldBeInstanceOf<KaspError.ArityMismatch>()
        unchanged()
        error { source("tool") { raise(KaspError.DatabaseError("gone")) } } shouldBe KaspError.DatabaseError("gone")
        unchanged()
        shouldThrow<IllegalStateException> { kasp { session.add { facts(Atom("a")); error("in the block") } } }
        unchanged()
        // Nothing of the failed additions is left, and the call that was under way goes on.
        kasp { session.add("m(n).") }
        session.all("not use(1)") shouldBe setOf("m(n) tool(1,saw)")
        setOf(first, iterator.next().toString()) shouldBe setOf("tool(1,saw)", "tool(1,saw) use(1)")
        iterator.hasNext() shouldBe false
    }

    test("a session that cannot start is an error") {
        either { Kasp.session("a :- ") }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()
        either { aspModule { +"#include \"other.lp\"." }.session() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()
    }

    test("objects of several increments: identity, references, named notation and navigation") {
        val saw = Tool(1, "saw")
        val axe = Tool(2, "axe")
        val module = aspModule {
            input("worker", listOf(Worker(1, listOf(saw))), alias = "w")
            +"{ loan(id: 7, tool: T) : tool(id: T) } = 1."
        }
        val loans = module.output<Loan>("loan")
        val session = kasp { module.session() }
        kasp { session.first(loans) }.shouldBeSome().single().tool shouldBeSameInstanceAs saw
        kasp {
            session.add {
                input("worker", listOf(Worker(2, listOf(axe))))
                // The alias of the first increment, and an input of its own.
                +"owned(T) :- [w.tools](2,T). :- loan(tool: T), not owned(T)."
            }
        }
        val answers = kasp { session.solve() }
        kasp { session.first(loans) }.shouldBeSome().single().tool shouldBeSameInstanceAs axe
        kasp { session.add { input("tool", listOf(Tool(2, "axe"), Tool(3, "awl"))); +"owned(3)." } }
        kasp { session.first(loans, "loan(id: 7, tool: 3)") }.shouldBeSome().single().tool shouldBe Tool(3, "awl")
        kasp { session.first(loans, "loan(id: 7, tool: 1)") }.shouldBeNone()
        // The answer sets of the earlier call still resolve to the objects of that time.
        kasp { answers.single()[loans] }.single().tool shouldBeSameInstanceAs axe
    }

    test("inputs are a snapshot, sources are read once and whole") {
        val values = mutableListOf(1)
        val tools = mutableListOf(Tool(1, "saw"))
        var reads = 0
        var columns = 0
        val module = aspModule {
            pushDown = true
            input("value", values)
            input("worker", listOf(Worker(1, tools)))
            selectiveSource("row", { columns++; listOf("key", "value") }) { selection ->
                reads++
                val wanted = selection(2)
                (1..3).map { Atom("row", Term.Num(it.toLong()), Term.Num(it * 10L)) }.filter { wanted is io.kasp.module.Selection.All || it.args[0] == Term.Num(1) }
            }
            +"#show one/1. one(V) :- row(1,V)."
        }
        val session = kasp { module.session() }
        values += 2
        tools += Tool(2, "axe")
        module += ":- one(10)."
        // The rules use only row(1,_), but an assumption may name another one.
        session.all("row(2,20), row(value: 30, key: 3)") shouldBe setOf("one(10)")
        session.all("value(2)").shouldBeEmpty()
        session.all("owns(1,2)").shouldBeEmpty()
        kasp { session.add("one(V) :- row(key: 3, value: V).") }
        session.all() shouldBe setOf("one(10) one(30)")
        reads shouldBe 1
        columns shouldBe 1
        // Input again, the object is read again, as it is now.
        kasp { session.add { input("worker", listOf(Worker(1, tools))) } }
        session.all("owns(1,1), owns(1,2)") shouldBe setOf("one(10) one(30)")
        // The module does not see the additions to the session either.
        kasp { module.solve().toList() }.shouldBeEmpty()
    }

    test("the first call gives the answer sets of module.solve() in the same order") {
        val module = aspModule { +queens }
        val fresh = kasp { module.solve().map { it.toString() }.toList() }
        fresh shouldHaveSize 4
        val session = kasp { module.session() }
        kasp { session.solve() }.map { it.toString() }.toList() shouldBe fresh
        // Every iteration solves anew.
        val again = kasp { session.solve(options = SolveOptions(models = 3)) }
        repeat(2) { again.toList() shouldHaveSize 3 }
        session.all() shouldBe fresh.toSet()
    }

    test("answer sets of earlier calls stay valid, read in turns with other calls and additions") {
        val session = kasp { aspModule { +queens }.session() }
        val all = session.all()
        val early = kasp { session.solve() }
        val a = early.iterator()
        val b = kasp { session.solve("not q(1,2)") }.iterator()
        val c = kasp { session.solve("q(1,3)") }.iterator()
        val found = List(3) { ArrayList<String>() }
        found[0] += a.next().toString()
        found[1] += b.next().toString()
        found[2] += c.next().toString()
        found[0] += a.next().toString()
        found[1] += b.next().toString()
        kasp { session.add(":- q(1,2). :- q(1,3).") }
        session.all() shouldBe all.filterNot { "q(1,2)" in it || "q(1,3)" in it }.toSet()
        a.forEach { found[0] += it.toString() }
        b.forEach { found[1] += it.toString() }
        c.forEach { found[2] += it.toString() }
        found[0] shouldContainExactlyInAnyOrder all
        found[1] shouldContainExactlyInAnyOrder all.filterNot { "q(1,2)" in it }
        found[2] shouldContainExactlyInAnyOrder all.filter { "q(1,3)" in it }
        early.map { it.toString() }.toSet() shouldBe all
    }

    test("weak constraints: the optimum of each call") {
        val session = kasp { Kasp.session("{ a; b }. :- not a, not b. :~ a. [1@1,a] :~ b. [2@1,b]") }
        fun optimum(assuming: String, options: SolveOptions) =
            kasp { session.solve(assuming, options) }.use { answers -> answers.map { it.toString() to it.cost.map(Cost::value) }.toList() }
        for (strategy in OptimizationStrategy.entries) for (threads in 1..2) {
            val options = SolveOptions(optimizationStrategy = strategy, threads = threads)
            optimum("", options) shouldBe listOf("a" to listOf(1L))
            optimum("not a", options) shouldBe listOf("b" to listOf(2L))
            optimum("a, b", options) shouldBe listOf("a b" to listOf(3L))
        }
        optimum("", SolveOptions(optimization = Optimization.IMPROVING)).last() shouldBe ("a" to listOf(1L))
        optimum("b", SolveOptions(optimization = Optimization.IGNORE)).toSet() shouldBe setOf("b" to listOf(2L), "a b" to listOf(3L))
        kasp { session.add(":~ a. [5@2]") }
        optimum("", SolveOptions()) shouldBe listOf("b" to listOf(0L, 2L))
    }

    test("several threads: the same answer sets, and none are left when the calls are over") {
        val session = kasp { aspModule { +queens }.session(SolveOptions(threads = 3)) }
        val all = session.all()
        repeat(3) { session.all("not q(1,2)", SolveOptions(threads = 3)) shouldBe all.filterNot { "q(1,2)" in it }.toSet() }
        kasp { session.first(relation<Pair<Int, Int>>("q"), "q(1,1)") }.shouldBeNone()
        solverThreads().shouldBeEmpty()
        // Many answer sets, of which few are read: closing ends the threads, and the session goes on.
        kasp { session.add("{ r(1..20) }.") }
        val many = kasp { session.solve("r(1)") }
        val iterator = many.iterator()
        repeat(5) { ("r(1)" in iterator.next()) shouldBe true }
        many.close()
        solverThreads().shouldBeEmpty()
        kasp { session.add(":- r(X), X > 1.") }
        session.all("r(1)").size shouldBe 4
        // Closed by another thread while this one waits for the only answer set of a long search.
        kasp { session.add("p(1..12). { in(P,H) : H = 1..11 } = 1 :- p(P). :- in(P,H), in(R,H), P < R.") }
        val hard = kasp { session.solve(options = SolveOptions(models = 1, threads = 2)) }
        val closer = Thread { Thread.sleep(200); hard.close() }.apply { start() }
        hard.toList().shouldBeEmpty()
        closer.join()
        solverThreads().shouldBeEmpty()
        session.all("q(1,1)", SolveOptions()).shouldBeEmpty()
    }

    test("a monitor observes one call") {
        fun AspSession.monitored(assuming: String = "", models: Int = 1): SolveStatistics {
            val monitor = SolveMonitor()
            kasp { solve(assuming, SolveOptions(models = models, monitor = monitor)).toList() }
            return monitor.statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value
        }
        val session = kasp { Kasp.session("p(1..8). { in(P,H) : H = 1..7 } = 1 :- p(P). :- free, in(P,H), in(R,H), P < R. { free }.") }
        val hard = session.monitored("free")
        hard.conflicts shouldBeGreaterThan 100
        (hard.groundingTime > Duration.ZERO) shouldBe true
        val easy = session.monitored("not free")
        // The counters start again, but what the engine learnt stays: "free" is false for good.
        easy.conflicts shouldBeLessThan 10
        easy.groundingTime shouldBe Duration.ZERO
        easy.groundAtoms shouldBe hard.groundAtoms
        easy.satVariables shouldBe hard.satVariables
        session.monitored("free").conflicts shouldBeLessThan 10
        kasp { session.add("a.") }
        val grown = session.monitored("a")
        (grown.groundingTime > Duration.ZERO) shouldBe true
        grown.groundAtoms shouldBe hard.groundAtoms + 1
    }

    test("the constants of a session cannot be changed") {
        val session = kasp { Kasp.session("p(n).", SolveOptions(constants = mapOf("n" to Term.Num(1)))) }
        shouldThrow<IllegalArgumentException> { kasp { session.solve(options = SolveOptions(constants = mapOf("n" to Term.Num(2)))) } }
        session.all(options = SolveOptions(constants = mapOf("n" to Term.Num(1)))) shouldBe setOf("p(1)")
        kasp { session.add("#const n = 3. q(n).") }
        session.all("q(n)", SolveOptions(models = 1)) shouldBe setOf("p(1) q(1)")
        kasp { session.add { constant("m", 5); +"r(m)." } }
        session.all("r(m)") shouldBe setOf("p(1) q(1) r(5)")
        session.toString() shouldBe "AspSession(module)"
    }

    test("the grounding threads of a session cannot be changed") {
        val session = kasp { Kasp.session("p.", SolveOptions(threads = 2)) }
        shouldThrow<IllegalArgumentException> { kasp { session.solve(options = SolveOptions(groundingThreads = 3)) } }
        shouldThrow<IllegalArgumentException> { kasp { session.isSatisfiable(options = SolveOptions(groundingThreads = 3)) } }
        session.all(options = SolveOptions(groundingThreads = 2)) shouldBe setOf("p")
        session.all(options = SolveOptions(threads = 4)) shouldBe setOf("p")
    }

    test("isSatisfiable says whether some answer set has the assumed literals") {
        val session = kasp { Kasp.session("{ a; b }. :- a, b. :~ not a. [1]") }
        kasp {
            session.isSatisfiable() shouldBe true
            session.isSatisfiable("b") shouldBe true // not optimal, but an answer set
            session.isSatisfiable("a, b") shouldBe false
            session.isSatisfiable("c") shouldBe false
            session.isSatisfiable(listOf(AtomLiteral(Atom("a"), negated = true))) shouldBe true
            session.add(":- b.")
            session.isSatisfiable("b") shouldBe false
        }
    }

    test("many additions and calls") {
        val session = kasp { Kasp.session("time(0). { on(T) } :- time(T). :- on(T), on(T+1). last(T) :- time(T), not time(T+1).") }
        for (t in 1..200) {
            kasp {
                session.add("time($t).")
                session.solve("on($t), last($t)").first()
                session.solve("on($t), on(${t - 1})").none() shouldBe true
            }
        }
    }
})
