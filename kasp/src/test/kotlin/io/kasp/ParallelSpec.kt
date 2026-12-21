package io.kasp

import arrow.core.Some
import io.kasp.cli.parseArguments
import io.kasp.cli.run
import io.kasp.ground.CoreRewriter
import io.kasp.ground.Grounder.Companion.ground
import io.kasp.solve.Cancellation
import io.kasp.solve.ClauseExchange
import io.kasp.solve.InitialPhase
import io.kasp.solve.RestartPolicy
import io.kasp.solve.SatSolver
import io.kasp.solve.SatTuning
import io.kasp.solve.cubes
import io.kasp.solve.negLit
import io.kasp.solve.portfolio
import io.kasp.solve.posLit
import io.kasp.solve.varOf
import io.kasp.syntax.parseProgram
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.longs.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.flatMap
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.map
import io.kotest.property.checkAll
import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.lang.ref.Reference
import kotlin.concurrent.thread

/** Random 3-SAT near the hardness peak; clauses are lists of DIMACS-style literals over `1..vars`. */
private class Sat3(val vars: Int, val clauses: List<List<Int>>) {
    fun satisfiedBy(model: Set<Int>): Boolean = clauses.all { c -> c.any { l -> (l > 0) == (Math.abs(l) in model) } }

    fun models(): Set<Set<Int>> = (0 until (1 shl vars)).map { mask ->
        (1..vars).filter { mask and (1 shl (it - 1)) != 0 }.toSet()
    }.filter(::satisfiedBy).toSet()

    fun load(solver: SatSolver): Boolean {
        repeat(vars) { solver.newVar() }
        return clauses.all { c -> solver.addClause(c.map { if (it > 0) posLit(it) else negLit(-it) }.toIntArray()) }
    }

    override fun toString(): String = clauses.joinToString(" ∧ ") { c -> c.joinToString(" ∨ ", "(", ")") }
}

private fun sat3s(vars: IntRange, clausesPerVar: IntRange = 4..5): Arb<Sat3> = Arb.int(vars).flatMap { n ->
    val literal = Arb.bind(Arb.int(1..n), Arb.boolean()) { v, neg -> if (neg) -v else v }
    Arb.list(Arb.list(literal, 3..3), n * clausesPerVar.first..n * clausesPerVar.last).map { Sat3(n, it) }
}

private fun SatSolver.trueVariables(vars: Int): Set<Int> = (1..vars).filter(::modelValue).toSet()

/** Pigeonhole with one pigeon too many, as clauses: unsatisfiable and hard for clause learning. */
private fun pigeonSolver(holes: Int, tuning: SatTuning = SatTuning.DEFAULT): SatSolver {
    val solver = SatSolver(tuning)
    val x = Array(holes + 1) { IntArray(holes) { solver.newVar() } }
    for (p in 0..holes) solver.addClause(IntArray(holes) { posLit(x[p][it]) })
    for (h in 0 until holes) for (p in 0..holes) for (q in p + 1..holes) solver.addClause(intArrayOf(negLit(x[p][h]), negLit(x[q][h])))
    return solver
}

/** The threads of parallel runs that are still alive. */
private fun solverThreads(): List<Thread> = Thread.getAllStackTraces().keys.filter { it.name.startsWith("kasp-") && it.isAlive }

/** Waits until no solver thread is alive (they end on their own once cancelled); false after [millis]. */
private fun noSolverThreads(millis: Long = 10_000, nudge: () -> Unit = {}): Boolean {
    val deadline = System.nanoTime() + millis * 1_000_000
    while (solverThreads().isNotEmpty()) {
        if (System.nanoTime() > deadline) return false
        nudge()
        Thread.sleep(10)
    }
    return true
}

private const val QUEENS = """
    row(1..n).
    { q(R,C) : row(C) } = 1 :- row(R).
    :- q(R1,C), q(R2,C), R1 < R2.
    :- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C2 - C1.
    :- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C1 - C2.
    #show q/2.
"""

private const val HAMILTON = """
    cell(1..k,1..k).
    adj(X,Y,X+1,Y) :- cell(X,Y), X < k.
    adj(X,Y,X,Y+1) :- cell(X,Y), Y < k.
    adj(X2,Y2,X1,Y1) :- adj(X1,Y1,X2,Y2).
    { in(X1,Y1,X2,Y2) } :- adj(X1,Y1,X2,Y2).
    :- cell(X,Y), not 1 = #count{ X2,Y2 : in(X,Y,X2,Y2) }.
    :- cell(X,Y), not 1 = #count{ X1,Y1 : in(X1,Y1,X,Y) }.
    reached(1,1).
    reached(X2,Y2) :- reached(X1,Y1), in(X1,Y1,X2,Y2).
    :- cell(X,Y), not reached(X,Y).
    #show in/4.
"""

private const val COVER = """
    node(1..n).
    edge(X,Y) :- node(X), node(Y), X < Y, (X * 7919 + Y * 104729) \ 100 < 12.
    { cover(X) } :- node(X).
    :- edge(X,Y), not cover(X), not cover(Y).
    :~ cover(X). [1@1,X]
    #show cover/1.
"""

private fun constants(vararg pairs: Pair<String, Int>) = pairs.associate { (k, v) -> k to term(v) }

@OptIn(ExperimentalKotest::class)
internal class ParallelSpec : FunSpec({

    // ------------------------------------------------------------------------------------------
    // SAT solver: cancellation, cubes, random choices, clause exchange
    // ------------------------------------------------------------------------------------------

    test("a solver whose cancellation is requested gives up, and searches again without it") {
        checkAll(fuzz(100, 61), sat3s(8..12)) { f ->
            val solver = SatSolver(AGGRESSIVE)
            if (f.load(solver)) {
                solver.cancellation = Cancellation().also { it.request() }
                solver.solve() shouldBe false
                // Nothing is decided by a cancelled call, unless the clauses are contradictory without any search.
                if (solver.ok) solver.cancelled shouldBe true
                solver.cancellation = null
                withClue(f) {
                    solver.solve() shouldBe f.models().isNotEmpty()
                    solver.cancelled shouldBe false
                    if (solver.ok) f.satisfiedBy(solver.trueVariables(f.vars)) shouldBe true
                }
            }
        }
    }

    test("a requested cancellation wins even when propagation alone finds the model (issue #24, seed 7980)") {
        // Unit clauses and implications assign every variable without a decision.
        val f = Sat3(3, listOf(listOf(1, 1, 1), listOf(-1, 2, 2), listOf(-2, -3, -3)))
        val solver = SatSolver(AGGRESSIVE)
        f.load(solver) shouldBe true
        solver.cancellation = Cancellation().also { it.request() }
        solver.solve() shouldBe false
        solver.cancelled shouldBe true
        solver.cancellation = null
        solver.solve() shouldBe true
        solver.trueVariables(3) shouldBe setOf(1, 2)
    }

    test("a cancellation with a parent is requested when either is") {
        val parent = Cancellation()
        val child = Cancellation(parent)
        val sibling = Cancellation(parent)
        child.requested shouldBe false
        child.request()
        child.requested shouldBe true
        parent.requested shouldBe false
        sibling.requested shouldBe false
        parent.request()
        sibling.requested shouldBe true
    }

    test("a long search ends soon after another thread requests its cancellation") {
        // 11 pigeons in 10 holes takes clause learning far longer than this test waits.
        val solver = pigeonSolver(10)
        val cancellation = Cancellation()
        solver.cancellation = cancellation
        var result = true
        val searching = thread(isDaemon = true) { result = solver.solve() }
        Thread.sleep(100)
        searching.isAlive shouldBe true
        cancellation.request()
        searching.join(10_000)
        searching.isAlive shouldBe false
        result shouldBe false
        solver.cancelled shouldBe true
        solver.ok shouldBe true
        solver.decisionLevel shouldBe 0
        solver.counters.conflicts shouldBeGreaterThan 0
    }

    test("the models of disjoint cubes that cover everything are all models, each once, on one solver") {
        // Decision-list cubes over the first variables, as the parallel enumeration makes them:
        // v1, ¬v1 ∧ v2, ..., ¬v1 ∧ ... ∧ ¬vn, combined over two groups.
        checkAll(fuzz(200, 62), sat3s(6..9, clausesPerVar = 2..3), Arb.int(1..3), Arb.int(0..2)) { f, first, second ->
            fun alternatives(group: List<Int>) = List(group.size + 1) { j -> List(minOf(j + 1, group.size)) { k -> if (k < j) negLit(group[k]) else posLit(group[k]) } }
            val groups = listOf((1..first).toList(), (first + 1..first + second).toList()).filter { it.isNotEmpty() }
            val cubes = groups.fold(listOf(emptyList<Int>())) { acc, g -> acc.flatMap { prefix -> alternatives(g).map { prefix + it } } }
            for (tuning in listOf(SatTuning.DEFAULT, AGGRESSIVE)) {
                val solver = SatSolver(tuning)
                val found = ArrayList<Set<Int>>()
                if (f.load(solver)) {
                    for (cube in cubes) {
                        val assumptions = cube.toIntArray()
                        var sat = solver.solve(assumptions)
                        while (sat) {
                            val model = solver.trueVariables(f.vars)
                            cube.all { solver.isTrue(it) } shouldBe true
                            found += model
                            sat = solver.blockDecisions() && solver.solve(assumptions)
                        }
                    }
                }
                withClue(f) {
                    found.size shouldBe found.toSet().size
                    // Not `shouldBe` on the sets: kotest takes very long to compare large sets of sets.
                    (found.toSet() == f.models()) shouldBe true
                }
            }
        }
    }

    test("seeds, random phases, random decisions and both restart policies keep the solver correct") {
        val tunings = portfolio(SatTuning.DEFAULT, 8) + portfolio(AGGRESSIVE, 8) +
            AGGRESSIVE.copy(seed = 5, initialPhase = InitialPhase.TRUE, randomDecisions = 0.5) +
            AGGRESSIVE.copy(initialPhase = InitialPhase.FALSE, randomDecisions = 1.0)
        checkAll(fuzz(150, 63), sat3s(8..12)) { f ->
            val expected = f.models()
            for (tuning in tunings) {
                val solver = SatSolver(tuning)
                val found = ArrayList<Set<Int>>()
                if (f.load(solver)) {
                    while (solver.solve()) {
                        found += solver.trueVariables(f.vars)
                        if (!solver.blockDecisions()) break
                    }
                }
                withClue("$tuning\n$f") {
                    found.size shouldBe found.toSet().size
                    found.size shouldBe expected.size
                    (found.toSet() == expected) shouldBe true
                }
            }
        }
    }

    test("a portfolio starts with the given settings and varies the others") {
        val engines = portfolio(SatTuning.DEFAULT, 8)
        engines[0] shouldBe SatTuning.DEFAULT
        engines.toSet() shouldHaveSize 8
        engines.drop(1).map { it.seed }.toSet() shouldHaveSize 7
        engines.map { it.restartPolicy }.toSet() shouldBe RestartPolicy.entries.toSet()
        portfolio(NO_GLUE_GLUCOSE, 2)[1].restartPolicy shouldBe RestartPolicy.LUBY
    }

    test("exported clauses hold in every model, and a solver that imports them stays correct") {
        var exportedClauses = 0
        var importedClauses = 0L
        checkAll(fuzz(300, 64), sat3s(8..12)) { f ->
            val models = f.models()
            val exported = ArrayList<IntArray>()
            val exporter = SatSolver(AGGRESSIVE)
            exporter.exchange = object : ClauseExchange {
                override fun export(lits: IntArray, lbd: Int) {
                    exported += lits
                }

                override fun poll(): IntArray? = null
            }
            val sat = f.load(exporter) && exporter.solve()
            withClue(f) {
                sat shouldBe models.isNotEmpty()
                for (clause in exported) {
                    models.all { m -> clause.any { l -> (l and 1 == 0) == (varOf(l) in m) } } shouldBe true
                }
            }
            exportedClauses += exported.size
            // The importer also gets a clause over a variable it does not have, which it must drop.
            val inbox = ArrayDeque(exported + intArrayOf(posLit(f.vars + 3)))
            val importer = SatSolver(AGGRESSIVE.copy(seed = 9, restartPolicy = RestartPolicy.GLUCOSE))
            importer.exchange = object : ClauseExchange {
                override fun export(lits: IntArray, lbd: Int) = Unit
                override fun poll(): IntArray? = inbox.removeFirstOrNull()
            }
            val found = ArrayList<Set<Int>>()
            if (f.load(importer)) {
                // Only the first call may import: blocking clauses are not shared in a portfolio either.
                if (importer.solve()) found += importer.trueVariables(f.vars)
            }
            importedClauses += importer.imported
            withClue(f) {
                found.size shouldBe minOf(1, models.size)
                found.all { it in models } shouldBe true
                // Everything is taken, unless the solver found a contradiction before it got that far.
                if (importer.ok) inbox.isEmpty() shouldBe true
            }
        }
        exportedClauses shouldBeGreaterThan 0
        importedClauses shouldBeGreaterThan 0L
    }

    // ------------------------------------------------------------------------------------------
    // Cubes of ground programs
    // ------------------------------------------------------------------------------------------

    test("every answer set lies in exactly one cube") {
        val programs = listOf(
            QUEENS to constants("n" to 6),
            HAMILTON to constants("k" to 4),
            COVER to constants("n" to 9),
            "{ a; b; c; d }. e | f :- a. g :- not b. :- c, d." to emptyMap(),
            "a | b | c. d | e :- a. { f } :- b." to emptyMap(),
            "p(1..3). q(X) :- p(X)." to emptyMap(),
        )
        for ((text, consts) in programs) {
            val gp = kasp { ground(CoreRewriter.rewrite(parseProgram(text, consts)), emptyList()) }
            val all = kasp { Kasp.solve(text, SolveOptions(models = 0, constants = consts, optimization = Optimization.IGNORE)).map { a -> a.atoms }.toList() }
            for (target in listOf(1, 2, 8, 32, 500)) {
                val cubes = cubes(gp, target)
                withClue("$text\ntarget $target, ${cubes.size} cubes") {
                    cubes.size shouldBeGreaterThan 0
                    if (target == 1) cubes.size shouldBe 1
                    for (answer in all) {
                        // Hidden atoms are not in the answer set; none of these programs has cubes over them.
                        cubes.count { cube -> cube.all { l -> (gp.atoms[l ushr 1] in answer) == (l and 1 == 0) } } shouldBe 1
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------------------------------
    // Answer sets with several threads
    // ------------------------------------------------------------------------------------------

    test("queens, Hamiltonian cycles and covers: the same answer sets with 1, 2, 4 and 7 threads") {
        val cases = listOf(
            Triple(QUEENS, constants("n" to 8), 92),
            Triple(HAMILTON, constants("k" to 4), 12),
            Triple(COVER, constants("n" to 16), -1),
        )
        for ((text, consts, expectedCount) in cases) {
            val sequential = answerList(text, SolveOptions(models = 0, constants = consts))
            if (expectedCount >= 0) sequential.size shouldBe expectedCount
            for (threads in listOf(2, 4, 7)) {
                withClue("$threads threads\n$text") {
                    val parallel = answerList(text, SolveOptions(models = 0, constants = consts, threads = threads))
                    parallel.size shouldBe parallel.toSet().size
                    parallel.toSet() shouldBe sequential.toSet()
                    val one = answerList(text, SolveOptions(models = 1, constants = consts, threads = threads))
                    one.size shouldBe 1
                    (one.single() in sequential) shouldBe true
                }
            }
        }
    }

    test("repeated parallel runs give the same answer sets and the same optimal cost") {
        val queens = answerList(QUEENS, SolveOptions(models = 0, constants = constants("n" to 6))).toSet()
        val covers = costedAnswerList(COVER, SolveOptions(models = 0, constants = constants("n" to 14))).toMap()
        repeat(25) {
            val q = answerList(QUEENS, SolveOptions(models = 0, constants = constants("n" to 6), threads = 4))
            q.size shouldBe queens.size
            q.toSet() shouldBe queens
            for (strategy in OptimizationStrategy.entries) {
                val all = SolveOptions(models = 0, constants = constants("n" to 14), optimizationStrategy = strategy, threads = 4)
                costedAnswerList(COVER, all).toMap() shouldBe covers
                costedAnswerList(COVER, all.copy(models = 1)).single().second shouldBe covers.values.first()
            }
        }
        noSolverThreads() shouldBe true
    }

    test("every iteration of a parallel sequence solves anew") {
        val answers = kasp { Kasp.solve("{ a; b; c }.", SolveOptions(models = 0, threads = 3)) }
        answers.use {
            it.map { a -> a.toString() }.toSet() shouldHaveSize 8
            it.count() shouldBe 8
        }
    }

    test("a portfolio proves that there is no answer set, and that there is no optimum") {
        val pigeons = "pigeon(1..7). hole(1..6). 1 { in(P,H) : hole(H) } 1 :- pigeon(P). :- in(P1,H), in(P2,H), P1 < P2."
        answerList(pigeons, SolveOptions(models = 1, threads = 4)).shouldBeEmpty()
        answerList(pigeons, SolveOptions(models = 0, threads = 4)).shouldBeEmpty()
        for (strategy in OptimizationStrategy.entries) {
            answerList("$pigeons :~ in(P,H). [H@1,P]", SolveOptions(models = 0, optimizationStrategy = strategy, threads = 4)).shouldBeEmpty()
        }
        answerList("a. :- a.", SolveOptions(models = 0, threads = 4)).shouldBeEmpty()
        noSolverThreads() shouldBe true
    }

    test("improving answer sets come from one search, whatever the number of threads") {
        val program = "{ a; b; c }. :~ a. [3@1] :~ not b. [2@1] :~ c. [1@1]"
        val options = SolveOptions(models = 0, optimization = Optimization.IMPROVING)
        costedAnswerList(program, options.copy(threads = 4)) shouldBe costedAnswerList(program, options)
    }

    test("the thread count must be positive") {
        shouldThrow<IllegalArgumentException> { SolveOptions(threads = 0) }
        SolveOptions().threads shouldBe 1
    }

    // ------------------------------------------------------------------------------------------
    // Threads: laziness, early termination, closing
    // ------------------------------------------------------------------------------------------

    test("no thread starts before the first answer set is asked for, and none is left after the last") {
        noSolverThreads() shouldBe true
        val answers = kasp { Kasp.solve("{ p(1..4) }.", SolveOptions(models = 0, threads = 4)) }
        val iterator = answers.iterator()
        solverThreads().shouldBeEmpty()
        iterator.hasNext() shouldBe true
        var count = 0
        while (iterator.hasNext()) {
            iterator.next()
            count++
        }
        count shouldBe 16
        solverThreads().shouldBeEmpty()
    }

    test("one answer set from a portfolio, and a limited number from an enumeration, leave no threads") {
        // 2^14 answer sets: far more than the hand-off queue holds.
        for (models in listOf(1, 3)) {
            val answers = kasp { Kasp.solve("{ p(1..14) }.", SolveOptions(models = models, threads = 4)) }
            answers.toList() shouldHaveSize models
            solverThreads().shouldBeEmpty()
        }
        val optimal = kasp { Kasp.solve(COVER, SolveOptions(models = 1, constants = constants("n" to 14), threads = 4)) }
        optimal.toList() shouldHaveSize 1
        solverThreads().shouldBeEmpty()
    }

    test("an abandoned enumeration has only daemon threads, and closing the sequence ends them") {
        val answers = kasp { Kasp.solve("{ p(1..14) }.", SolveOptions(models = 0, threads = 4)) }
        val iterator = answers.iterator()
        iterator.next()
        // The threads are waiting with answer sets nobody takes.
        val waiting = solverThreads()
        waiting.size shouldBeGreaterThan 0
        waiting.all { it.isDaemon } shouldBe true
        // Until here: the threads also end once the abandoned iterator is garbage collected.
        Reference.reachabilityFence(iterator)
        Thread.getAllStackTraces().keys.filter { it.name.startsWith("kasp-") }.none { it.isAlive && !it.isDaemon } shouldBe true
        answers.close()
        // close() waits for the threads, so they are gone when it returns.
        solverThreads().shouldBeEmpty()
        // A closed sequence has no more answer sets, and starts no threads.
        answers.toList().shouldBeEmpty()
        solverThreads().shouldBeEmpty()
        answers.close()
    }

    test("use closes the sequence when the consumer stops early or fails") {
        val options = SolveOptions(models = 0, threads = 4)
        kasp { Kasp.solve("{ p(1..14) }.", options) }.use { it.take(5).toList() } shouldHaveSize 5
        solverThreads().shouldBeEmpty()
        shouldThrow<IllegalStateException> {
            kasp { Kasp.solve("{ p(1..14) }.", options) }.use { it.forEach { _ -> error("the consumer fails") } }
        }
        solverThreads().shouldBeEmpty()
        // Closing ends an iteration that another thread is in the middle of.
        val answers = kasp { Kasp.solve("{ p(1..14) }.", options) }
        val iterator = answers.iterator()
        repeat(3) { iterator.next() }
        answers.close()
        var rest = 0
        while (iterator.hasNext()) {
            iterator.next()
            rest++
        }
        (rest < (1 shl 14) - 3) shouldBe true
        solverThreads().shouldBeEmpty()
    }

    test("the threads of an abandoned iteration end once its iterator is garbage collected") {
        fun abandon() {
            kasp { Kasp.solve("{ p(1..14) }.", SolveOptions(models = 0, threads = 4)) }.take(2).toList() shouldHaveSize 2
        }
        abandon()
        noSolverThreads(30_000) { System.gc() } shouldBe true
    }

    test("an abandoned optimal enumeration can be closed") {
        val text = "{ p(1..12) }. :~ p(1). [1@1]"
        val answers = kasp { Kasp.solve(text, SolveOptions(models = 0, threads = 4)) }
        answers.first().cost shouldBe listOf(Cost(1, 0))
        answers.close()
        solverThreads().shouldBeEmpty()
    }

    // ------------------------------------------------------------------------------------------
    // Statistics and command line
    // ------------------------------------------------------------------------------------------

    test("statistics of a parallel run: thread count, summed counters and the portfolio's winner") {
        val enumeration = SolveMonitor()
        answerList(QUEENS, SolveOptions(models = 0, constants = constants("n" to 7), monitor = enumeration, threads = 4)) shouldHaveSize 40
        enumeration.statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value.let { s ->
            s.threads shouldBe 4
            s.portfolioWinner.isNone() shouldBe true
            s.conflicts shouldBeGreaterThan 0
            s.decisions shouldBeGreaterThan 0
            s.satVariables shouldBeGreaterThan 0
            s.satClauses shouldBeGreaterThan 0
            s.toString() shouldContain "threads: 4"
            s.toString() shouldNotContain "portfolio winner"
        }
        val portfolio = SolveMonitor()
        answerList(QUEENS, SolveOptions(models = 1, constants = constants("n" to 7), monitor = portfolio, threads = 4)) shouldHaveSize 1
        portfolio.statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value.let { s ->
            s.threads shouldBe 4
            s.portfolioWinner.shouldBeInstanceOf<Some<String>>().value shouldContain "engine "
            s.toString() shouldContain "portfolio winner: engine "
        }
        val optimum = SolveMonitor()
        answerList(COVER, SolveOptions(models = 1, constants = constants("n" to 12), monitor = optimum, threads = 4)) shouldHaveSize 1
        val winner = optimum.statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value.portfolioWinner.shouldBeInstanceOf<Some<String>>().value
        (("core-guided" in winner) || ("branch and bound" in winner)) shouldBe true
        // One thread: nothing about threads is printed, as before.
        val sequential = SolveMonitor()
        answerList("{ a }.", SolveOptions(models = 0, monitor = sequential)) shouldHaveSize 2
        sequential.statistics().shouldBeInstanceOf<Some<SolveStatistics>>().value.let { s ->
            s.threads shouldBe 1
            s.toString() shouldNotContain "threads"
            s.toString() shouldNotContain "portfolio"
        }
    }

    test("-t and --threads set the number of threads") {
        parseArguments(emptyList()).shouldBeRight().threads shouldBe 1
        parseArguments(listOf("-t", "4")).shouldBeRight().threads shouldBe 4
        parseArguments(listOf("--threads", "2")).shouldBeRight().threads shouldBe 2
        parseArguments(listOf("--threads=8")).shouldBeRight().threads shouldBe 8
        parseArguments(listOf("-t", "0")).shouldBeLeft() shouldBe "-t expects a positive number"
        parseArguments(listOf("--threads", "many")).shouldBeLeft() shouldBe "--threads expects a positive number"
        parseArguments(listOf("-t")).shouldBeLeft() shouldBe "option -t needs a value"

        fun cli(vararg args: String, stdin: String): Pair<String, String> {
            val out = ByteArrayOutputStream()
            val err = ByteArrayOutputStream()
            run(parseArguments(args.toList()).shouldBeRight(), PrintStream(out, true), PrintStream(err, true)) { stdin } shouldBe 0
            return out.toString().trim() to err.toString().trim()
        }
        cli("--help", stdin = "").first shouldContain "-t, --threads N"
        val (all, stats) = cli("-n", "0", "-t", "3", "--stats", stdin = "{ a; b }. :- a, b.")
        all.lines().filter { !it.startsWith("Answer") }.take(3).sorted() shouldBe listOf("", "a", "b")
        all shouldContain "Models: 3"
        stats shouldContain "threads: 3"
        val (one, winner) = cli("-t", "2", "--stats", stdin = "{ a; b }. :- not a. :- not b.")
        one.lines() shouldBe listOf("Answer: 1", "a b", "SATISFIABLE", "Models: 1")
        winner shouldContain "portfolio winner"
        cli("-t", "4", "-n", "0", stdin = "{ a; b }. :~ a. [1@1] :~ not b. [2@1] :- not a, not b.").first.lines() shouldBe
            listOf("Answer: 1", "b", "Optimization: 0", "SATISFIABLE", "OPTIMUM FOUND", "Models: 1")
        cli("-t", "4", stdin = "a :- not a.").first shouldContain "UNSATISFIABLE"
        solverThreads().shouldBeEmpty()
    }
})

