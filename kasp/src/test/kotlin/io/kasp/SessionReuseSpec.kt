package io.kasp

import arrow.core.raise.either
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GBody
import io.kasp.ground.Grounder.Companion.ground
import io.kasp.ground.GroundParallelism
import io.kasp.ground.GroundProgram
import io.kasp.ground.KeptGrounder
import io.kasp.solve.KeptProgram
import io.kasp.solve.SatTuning
import io.kasp.solve.SolverCounters
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.shouldBe
import kotlin.random.Random

/** What a session keeps when it grows, and when it starts over (docs/multi-shot.md). */
@OptIn(ExperimentalKotest::class)
internal class SessionReuseSpec : FunSpec({

    /** All answer sets, sorted; with `#show`, several may look the same. */
    fun AspSession.all(assuming: String = ""): List<String> = kasp { solve(assuming) }.map { it.toString() }.toList().sorted()

    /** A session with [first], whose solver has run and is kept. */
    fun started(first: String): AspSession = kasp { Kasp.session(first) }.also {
        kasp { it.isSatisfiable() }
        it.hasEngine shouldBe true
    }

    /** Each addition: the first program, what is added, and what is kept: the solver, and the grounder. */
    class Addition(val first: String, val increment: String, val solver: Boolean, val grounder: Boolean)
    val additions = listOf(
        Addition("{a; b}.", ":- a, b.", true, true),
        Addition("{a; b}.", "c :- a. {d} :- not b. e(1).", true, true),
        Addition("{a}. b :- a.", "{c}. b :- c.", false, false),
        Addition("{a}. b :- a.", "b.", false, false),
        Addition("{a; b}.", "a.", false, false),
        Addition("a. {b}.", "a :- b.", true, false), // a is a fact: the rule is dropped
        Addition("{b}. a :- b, not c.", "{c}.", false, false),
        Addition("a :- not c.", "{c}.", false, false), // a was a fact, and is none now
        Addition("{b}. a :- b, c.", "{c}.", true, false), // the rule had no instance: a is a new atom
        Addition("row(1..2). col(1..2). { q(R,C) : col(C) } = 1 :- row(R).", "col(3).", false, false),
        Addition("block(1..2). time(1). { move(B,T) : block(B) } 1 :- time(T). :- move(1,T), move(2,T+1).", "time(2).", true, false),
        Addition("{q(1)}. ok :- #count{X : q(X)} <= 1.", "{q(2)}.", false, false),
        Addition("{q(1)}. n(N) :- N = #count{X : q(X)}.", "{q(2)}.", false, false),
        Addition("{q(1..2)}. n(X,N) :- X = 1..3, N = #count{Y : q(Y), Y < X}.", "m(N) :- N = #count{X : n(X,1)}.", true, true),
        Addition("{a; b}.", "#show a/0. #show d/0. {d}.", true, true),
        Addition("#show a/0. {a; b}.", "#show b/0. b(1).", true, true),
        Addition("{a(n)}. #const n = 1.", "#const n = 2.", false, false),
        Addition("{a(n)}. #const n = 1.", "#const m = 2. {b(m)}.", true, true),
        Addition("{p(1..3)}. :- p(n). #const n = 1.", "#const n = 2.", false, false), // only a constraint has changed
        Addition("#external b. {c}. a :- b, c. d :- c.", "b :- c.", false, false),
        Addition("#external b. [true] {c}. a :- b, c.", "b :- c.", false, false),
        Addition("{a}. b :- a, c.", "#external c. [true]", true, false),
        Addition("#external b. {c}.", "b.", false, false), // no rule has b: only that it is a fact now is new
        Addition("#external b. {c}. a :- b, c.", ":- b, a.", true, true),
        Addition("#external b. {c}. a :- b, c.", "{b}.", true, false), // now a choice of the program: the same ground rule
        Addition("#external b. [true] {c}. a :- b, c.", "#external b. [release]", false, false),
        Addition("#external b. [free] {c}. a :- b, c.", "#external e : c. [free] f :- e, b.", true, true),
        // While a program is grounded, the value of an external atom is not known: that of b must not be for e and z.
        Addition("#external b. [true] {c}. a :- b, c.", "#external e : not b. [true] f :- e. g :- not b.", true, true),
        Addition("#external b. [true] {c}.", "#external z. [true] {z} :- not b.", true, true),
        Addition("#external b. [free] {c}.", "#external z. [true] {z} :- b.", true, true),
        // The same choice again, but with a bound: its body is then an atom of its own, and z is defined (issue #34).
        Addition("#external z. [true] {z} :- z. {c}.", "1 {z} :- z.", false, false),
        Addition("#external z. {z} :- z. {c}.", "1 {z} :- z.", false, false),
        Addition("{a}. b :- a. c :- b.", "b :- c.", false, false), // a loop through old atoms
        Addition("{a}. b :- a.", "c :- d. d :- c. d :- b. e | f :- c. e :- f. f :- e.", true, true), // loops of new atoms
        // Recursive aggregates, encoded with auxiliary atoms, in the old rules and in the new ones.
        Addition(
            "{a; b}. p(1) :- a. p(2) :- b. p(3) :- #count{X : p(X)} >= 2. p(1) :- p(3).",
            "q(1) :- a. q(2) :- b. q(3) :- #count{X : q(X)} >= 2. q(1) :- q(3). q(2) :- p(3), #count{X : q(X)} >= 2.",
            true, true,
        ),
        Addition("{p(1,2)}. a :- not p(1,_).", "{c}. b :- not p(1,_), c. d :- not p(_,2), not c.", true, true),
        Addition("{a}. b :- a.", "b | c.", false, false),
        Addition("{a}. b :- a.", "{ b; c }.", false, false),
        Addition("{p(1..2)}.", "-p(1). -p(X) :- p(X-1).", true, true),
        Addition("{p(1..2)}. -p(1).", "-p(2).", true, false),
        Addition("{a; b}.", ":~ a. [1]", false, true),
        Addition("{a}. :- a. :- not a.", "b.", true, true), // no answer set, then as now
        Addition("{a}. :- not b.", "{b}.", false, false), // the old constraint always held
        Addition("{a}. b(1).", "b(1,2). c(X) :- b(X,Y), a.", true, true), // the same name, another arity
        Addition("{a}. b(1).", "", true, true),
        Addition("{a}. b(1).", "b(1).", true, false),
    )

    test("additions that keep the solver or the grounder, and those that start over") {
        for (addition in additions) withClue("${addition.first}\n${addition.increment}") {
            val (first, increment) = addition.first to addition.increment
            val session = started(first)
            kasp { session.add(increment) }
            session.hasEngine shouldBe addition.solver
            session.extensions shouldBe if (addition.grounder) 1 else 0
            // By the kept solver one by one, and in one enumeration.
            val expected = kasp { Kasp.solve("$first $increment") }.map { it.toString() }.toList().sorted()
            val atoms = expected.flatMap { it.split(" ") }.filter { it.isNotEmpty() }.distinct()
            for (atom in atoms) {
                kasp { session.isSatisfiable("not $atom") } shouldBe answers("$first $increment :- $atom.", SolveOptions(models = 1, optimization = Optimization.IGNORE)).any()
            }
            session.all() shouldBe expected
        }
    }

    test("the kept solver has what it learnt before an addition, and after several without a call") {
        fun AspSession.conflicts(assuming: String): Long {
            val monitor = SolveMonitor()
            kasp { solve(assuming, SolveOptions(models = 1, monitor = monitor)).any() } shouldBe false
            return monitor.statistics().getOrNull()!!.conflicts
        }
        val session = kasp { Kasp.session("p(1..7). { in(P,H) : H = 1..6 } = 1 :- p(P). :- free, in(P,H), in(R,H), P < R. { free }.") }
        (session.conflicts("free") > 100) shouldBe true
        kasp {
            session.add("a :- not free.")
            session.add("b(1..3) :- a. { c } :- not a.")
            session.add(":- c.")
        }
        session.conflicts("free") shouldBeLessThan 10
        session.conflicts("not a") shouldBeLessThan 10
        kasp { session.isSatisfiable("b(2), not c") } shouldBe true
    }

    test("answer sets read while the solver has moved on to a larger program") {
        val session = kasp { Kasp.session("{a; b}. :- a, b.") }
        // One answer set read, none read, and all read.
        val begun = kasp { session.solve() }.iterator()
        val found = arrayListOf(begun.next().toString())
        val unread = kasp { session.solve("not a") }
        kasp { session.isSatisfiable() }
        val last = kasp { session.solve("not b") }.iterator()
        val foundLast = arrayListOf(last.next().toString())
        // The answer set of `last` is the one that the solver holds: it could go on with it.
        kasp { session.add("{c} :- not a.") }
        session.hasEngine shouldBe true
        last.forEach { foundLast += it.toString() }
        session.hasEngine shouldBe true
        kasp { session.isSatisfiable("c") } shouldBe true
        begun.forEach { found += it.toString() }
        found shouldContainExactlyInAnyOrder listOf("", "a", "b")
        foundLast shouldContainExactlyInAnyOrder listOf("", "a")
        unread.map { it.toString() }.toList() shouldContainExactlyInAnyOrder listOf("", "b")
        session.hasEngine shouldBe true
        session.all() shouldBe listOf("", "a", "b", "b c", "c")
        // An enumeration has taken the solver: there is none to keep.
        kasp { session.add("d.") }
        session.hasEngine shouldBe false
        session.all("c") shouldBe listOf("b c d", "c d")
    }

    test("an addition with an error, and one on several threads, leave the kept solver") {
        val session = started("{a; b}.")
        runCatching { kasp { session.add("c(X) :- not a.") } }.isFailure shouldBe true
        session.hasEngine shouldBe true
        kasp { session.add(":- a, b.") }
        kasp { session.solve(options = SolveOptions(threads = 2)) }.map { it.toString() }.toSet() shouldBe setOf("", "a", "b")
        session.hasEngine shouldBe true
        session.all() shouldBe listOf("", "a", "b")
    }

    /** The rules of [gp] and its facts, whatever the numbers and order of its atoms; `null` if it has numbered auxiliary atoms. */
    fun canonical(gp: GroundProgram): Set<Any>? {
        if (gp.atoms.any { it.predicate.startsWith("__agg") }) return null
        fun atoms(ids: List<Int>) = ids.map { gp.atoms[it] }.toSet()
        fun body(b: GBody) = listOf(
            atoms(b.pos), atoms(b.neg),
            b.aggs.map { l -> listOf(l.negated, l.aggregate.function, l.aggregate.guards, l.aggregate.elements.map { Triple(it.tuple, atoms(it.pos), atoms(it.neg)) }.toSet()) }.toSet(),
        )
        return gp.atoms.mapIndexed { i, a -> Triple(a, gp.certain[i], gp.shown[i]) }.toSet<Any>() + gp.rules.map { Triple(it.kind, atoms(it.head), body(it.body)) } +
            gp.weak.map { listOf(body(it.body), it.weight, it.level, it.key) } + gp.inconsistent + gp.externals
    }

    test("an extended ground program is that of grounding from scratch") {
        var extended = 0
        var compared = 0
        val config = fuzz(700, 0)
        for (i in 0 until config.iterations!!) {
            val seed = config.seed!! + i
            val r = Random(seed)
            val parallelism = if (seed % 4 > 0) GroundParallelism() else GroundParallelism(3, minWork = 0, partWork = 2, adaptive = false)
            val kept = KeptGrounder(parallelism)
            var text = ""
            var lines = layeredProgram(r)
            while (lines.isNotEmpty()) {
                val n = r.nextInt(1, 6)
                val next = text + lines.take(n).joinToString("\n", "\n")
                lines = lines.drop(n)
                val before = kept.extensions
                val program = CoreRewriter.rewrite(kasp { parseProgram(next) }, assignable = true)
                val scratch = either { ground(program, emptyList()) }
                val grown = either { kept.ground(program, emptySet()) }
                withClue("seed $seed\n$next") {
                    grown.isLeft() shouldBe scratch.isLeft()
                    if (grown.isLeft()) return@withClue
                    text = next
                    if (kept.extensions == before) return@withClue
                    extended++
                    val expected = canonical(scratch.getOrNull()!!)
                    if (expected != null) compared++
                    canonical(grown.getOrNull()!!) shouldBe expected
                }
            }
        }
        withClue("$extended extended, $compared compared") { (extended > 500 && compared > 400) shouldBe true }
    }

    test("a program that does not contain the last one grounded, as when an addition failed after it was grounded") {
        val kept = KeptGrounder(GroundParallelism())
        fun kept(text: String, vararg facts: String) = canonical(kasp { kept.ground(CoreRewriter.rewrite(parseProgram(text), assignable = true), facts.map { Atom(it) }.toSet()) })
        fun scratch(text: String, vararg facts: String) = canonical(kasp { ground(CoreRewriter.rewrite(parseProgram(text), assignable = true), facts.map { Atom(it) }) })
        for ((text, facts) in listOf("{a}." to "u", "{a}. x." to "u", "{a}. y :- not x, a." to "u", "{a}. y :- not x, a. z :- not v." to "w", "{a}. y :- not x, a." to "w")) {
            kept(text, facts) shouldBe scratch(text, facts)
        }
        kept.extensions shouldBe 1
    }

    test("an error while the grounder is extended leaves the session as it was") {
        val session = started("{a; b}. c :- a. #external e. [true]")
        // The error comes after new atoms and rules have been grounded, in a call that has ended by then.
        either { session.add("d. f :- d, a. :~ d. [x@1]") }.isLeft() shouldBe true
        session.extensions shouldBe 1
        session.hasEngine shouldBe true
        session.all() shouldBe listOf("a b c e", "a c e", "b e", "e")
        // The grounder was dropped: `d` and `f` are not there, and this addition starts over.
        kasp { session.isSatisfiable() }
        kasp { session.add("g :- not d, not f.") }
        session.extensions shouldBe 1
        session.hasEngine shouldBe true
        session.all("a, b") shouldBe listOf("a b c e g")
        kasp { session.add("h(1..2) :- g, not b.") }
        session.extensions shouldBe 2
        either { session.add("i(X) :- not h(X).") }.isLeft() shouldBe true
        session.all("a, not b") shouldBe listOf("a c e g h(1) h(2)")
        // Running out of stack in the middle: the terms grow without end.
        kasp { session.add(":- b.") }
        session.extensions shouldBe 3 // with the one that failed
        kasp { session.add("j.") }
        var failure: Throwable? = null
        Thread(null, { failure = runCatching { kasp { session.add("l(0). l(f(X)) :- l(X). m :- a.") } }.exceptionOrNull() }, "small", 1 shl 18)
            .apply { start(); join() }
        (failure is StackOverflowError) shouldBe true
        session.extensions shouldBe 5
        session.all("a") shouldBe listOf("a c e g h(1) h(2) j")
        kasp { session.add("n :- not l(0), not m.") }
        session.extensions shouldBe 5
        session.all("a") shouldBe listOf("a c e g h(1) h(2) j n")
    }

    test("objects given as they are: facts of old and of new predicates") {
        val tools = listOf(Tool(1, "saw"), Tool(2, "axe"))
        val session = kasp {
            aspModule {
                input("tool", tools)
                +"{ use(T) } :- tool(T,_). :- use(1), use(2)."
            }.session()
        }
        kasp { session.isSatisfiable() }
        // A new predicate: both go on. An old one: the rules are instantiated again, and only those of the solver stay.
        kasp { session.add { input("loan", listOf(Loan(7, tools[1]))); +"lent(T) :- loan(id: I, tool: T). :- lent(T), use(T)." } }
        (session.extensions to session.hasEngine) shouldBe (1 to true)
        kasp { session.isSatisfiable("use(2)") } shouldBe false
        kasp { session.add { input("tool", listOf(Tool(3, "awl"))) } }
        (session.extensions to session.hasEngine) shouldBe (1 to true)
        kasp { session.isSatisfiable("use(1), use(3)") } shouldBe true
        kasp { session.add { facts(Atom("use", Term.Num(1))) } }
        (session.extensions to session.hasEngine) shouldBe (1 to false)
        session.all() shouldBe listOf("lent(2) loan(7,2) tool(1,saw) tool(2,axe) tool(3,awl) use(1)", "lent(2) loan(7,2) tool(1,saw) tool(2,axe) tool(3,awl) use(1) use(3)")
        // Navigation and projection give predicates of their own, numbered as in the whole program.
        kasp { session.add { input("worker", listOf(Worker(1, tools)), alias = "w"); +"has(T) :- [w.tools](1,T). none(T) :- tool(T,_), not loan(_,T)." } }
        session.extensions shouldBe 2
        kasp { session.add("also(T) :- [w.tools](1,T), not loan(_,T). name(T,N) :- [w.tools.name](1,N), tool(T,N).") }
        session.extensions shouldBe 3
        kasp { session.isSatisfiable("also(1), not also(2), none(1), none(3), not none(2), has(2), name(2,axe), not name(3,awl)") } shouldBe true
    }

    test("a failure while the solver is extended drops it") {
        /** Terms that memory runs out for, as soon as [fails] is set. */
        class Fragile(val terms: List<Term>) : AbstractList<Term>() {
            var fails = false
            override val size get() = if (fails) throw OutOfMemoryError("test") else terms.size
            override fun get(index: Int) = if (fails) throw OutOfMemoryError("test") else terms[index]
        }
        fun ground(text: String) = kasp { ground(CoreRewriter.rewrite(parseProgram(text)), emptyList()) }
        fun KeptProgram.all() = answerSets(IntArray(0), 0, Optimization.OPTIMAL, OptimizationStrategy.BRANCH_AND_BOUND, SolverCounters(), 1).count()
        fun KeptProgram.any() = answerSets(IntArray(0), 1, Optimization.OPTIMAL, OptimizationStrategy.BRANCH_AND_BOUND, SolverCounters(), 1).any()

        val small = KeptProgram(ground("{a; b}."), SatTuning.DEFAULT)
        small.any() shouldBe true
        val key = ArrayList<Fragile>()
        val next = ground("{a; b}. {c}. d :- c, #count{ 1 : a; 2 : b } >= 1. :- #count{ 1 : a; 2 : b; 3 : c } > 2.").let { gp ->
            GroundProgram(
                gp.atoms, gp.certain, gp.shown,
                gp.rules.map { r ->
                    r.copy(body = r.body.copy(aggs = r.body.aggs.map { l ->
                        l.copy(aggregate = l.aggregate.copy(elements = l.aggregate.elements.map { e -> e.copy(tuple = Fragile(e.tuple).also { key += it }) }))
                    }))
                },
                gp.weak, gp.inconsistent,
            )
        }
        val grown = small.grownTo(next)
        grown.hasEngine shouldBe true
        key.forEach { it.fails = true }
        shouldThrow<OutOfMemoryError> { grown.any() }
        grown.hasEngine shouldBe false
        key.forEach { it.fails = false }
        grown.any() shouldBe true
        grown.hasEngine shouldBe true
        grown.all() shouldBe 7
        small.all() shouldBe 4
    }
})
