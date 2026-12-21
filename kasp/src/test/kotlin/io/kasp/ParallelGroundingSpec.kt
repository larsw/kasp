package io.kasp

import arrow.core.Some
import arrow.core.raise.either
import io.kasp.cli.Command
import io.kasp.cli.run
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundParallelism
import io.kasp.ground.Grounder
import io.kasp.ground.OrderedTasks
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.longs.shouldBeLessThan
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.shouldBe
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.PrintStream
import java.nio.file.Files
import java.util.concurrent.CompletableFuture
import java.util.concurrent.CopyOnWriteArrayList
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import kotlin.random.Random

/**
 * The ground program must not depend on the number of threads: not its atoms, not their order, nor
 * the rules, which are compared as text. By default small rules are grounded on one thread, so most
 * tests here split every match that can be split, into parts of one candidate.
 */
internal class ParallelGroundingSpec : FunSpec({

    /** Grounding threads that are still alive: none once grounding has returned. */
    fun groundingThreads() = Thread.getAllStackTraces().keys.filter { it.name.startsWith("kasp-ground") && it.isAlive }

    fun constants(vararg values: Pair<String, Int>): Map<String, Term> = values.associate { it.first to Term.Num(it.second.toLong()) }

    /** The ground program as text, or the error message. */
    fun ground(program: String, parallelism: GroundParallelism, constants: Map<String, Term> = emptyMap()): String =
        either { groundText(parseProgram(program, constants), parallelism) }.fold({ "error: ${it.message}" }, { it })

    /**
     * Splits whatever can be split, into parts with about [partWork] candidates that hold at most [budget]
     * words, and all parts ahead at most [total], and goes on with a split whatever it costs, unless [adaptive].
     */
    fun eager(threads: Int, partWork: Long = 1, budget: Int = 1 shl 16, total: Long = 1L shl 21, adaptive: Boolean = false) =
        GroundParallelism(threads, minWork = 0, partWork = partWork, partBudget = budget, budget = total, adaptive = adaptive)

    /** Runs the command line in a JVM of its own, with a heap of [heap]; returns its exit status and output. */
    fun commandLine(heap: String, vararg arguments: String): Pair<Int, String> {
        val java = ProcessHandle.current().info().command().orElse("java")
        val process = ProcessBuilder(java, "-Xmx$heap", "-cp", System.getProperty("java.class.path"), "io.kasp.cli.MainKt", *arguments)
            .redirectError(ProcessBuilder.Redirect.INHERIT)
            .start()
        val output = CompletableFuture.supplyAsync { process.inputStream.bufferedReader().readText() }
        if (!process.waitFor(120, TimeUnit.SECONDS)) {
            process.destroyForcibly()
            error("no result after 120 s: ${arguments.toList()}")
        }
        return process.exitValue() to output.get()
    }

    /** Grounds [program] on one thread and on several; returns the ground program and the matches split. */
    fun check(program: String, constants: Map<String, Term> = emptyMap()): Pair<String, Int> {
        val expected = ground(program, GroundParallelism(), constants)
        // With a budget of 96 words for a part (about two ground rules), and of 160 for the parts ahead,
        // most parts are left incomplete, for the calling thread to finish.
        val splits = listOf(eager(2), eager(3, partWork = 7, budget = 96, total = 160), eager(8, adaptive = true)).map { parallelism ->
            withClue("${parallelism.threads} threads, parts of ${parallelism.partWork}, budget ${parallelism.partBudget} and ${parallelism.budget}, $constants\n$program") {
                // Not shouldBe at once: it would build a diff of large texts.
                val actual = ground(program, parallelism, constants)
                if (actual != expected) actual shouldBe expected
            }
            parallelism.splits
        }
        return expected to splits.sum()
    }

    /** The sections of a resource file: the text after each `### name` line, by name. */
    fun sections(resource: String): Map<String, String> {
        val text = checkNotNull(ParallelGroundingSpec::class.java.getResource(resource)) { "missing $resource" }.readText()
        return text.split(Regex("^### ", RegexOption.MULTILINE)).drop(1).associate { it.substringBefore('\n') to it.substringAfter('\n') }
    }

    for (set in listOf("bench", "edge", "spec", "random", "language")) {
        test("golden cases ($set): the same ground program on several threads") {
            sections("/grounding/$set.cases").values.sumOf { check(it).second } shouldBeGreaterThan 0
        }
    }

    test("examples: the same ground program on several threads") {
        val directory = File(checkNotNull(ParallelGroundingSpec::class.java.getResource("/examples")).toURI())
        val encodings = directory.listFiles().orEmpty().filter { it.name.endsWith(".lp") && !it.name.endsWith(".instance.lp") }
        encodings.size shouldBeGreaterThan 15
        for (encoding in encodings) {
            val instance = File(directory, encoding.name.removeSuffix(".lp").replace("chromatic_number", "graph_coloring") + ".instance.lp")
            val (text, splits) = check(encoding.readText() + "\n" + if (instance.exists()) instance.readText() else "")
            withClue(encoding.name) {
                text.startsWith("error") shouldBe false
                splits shouldBeGreaterThan 0
            }
        }
    }

    test("larger benchmark programs: the same ground program with the default thresholds") {
        val bench = sections("/grounding/bench.cases")
        val cases = listOf(
            Triple(bench.getValue("bench-coloring"), constants("n" to 1000), true),
            Triple(bench.getValue("bench-queens"), constants("n" to 25), true),
            // A chain is a long series of tiny joins: nothing to split but the final simplification.
            Triple(bench.getValue("bench-closure"), constants("n" to 150), false),
        )
        for ((text, constants, split) in cases) {
            val expected = ground(text, GroundParallelism(), constants)
            for (threads in listOf(2, 4, 8)) {
                val parallelism = GroundParallelism(threads)
                withClue("$threads threads, $constants\n$text") {
                    (ground(text, parallelism, constants) == expected) shouldBe true
                    (parallelism.splits > 0) shouldBe split
                }
            }
        }
    }

    test("joins that depend on the atoms their rule adds") {
        // The second match of t sees the atoms added by earlier instances of the same pass.
        check("e(1..12,1). e(X,X+1) :- e(X,1). e(7,3). t(X,Y) :- e(X,Y). t(X,Z) :- t(X,Y), t(Y,Z).").second shouldBeGreaterThan 0
        check("{ p(1..6) }. q(X,Y) :- p(X), p(Y). p(X+Y) :- q(X,Y), p(Y), X+Y < 30.")
        check("a(1..5). b(X,Y) | b(Y,X) :- a(X), a(Y), not b(X,X). b(X,Z) :- b(X,Y), b(Y,Z), not a(Z+1).")
        // The bindings before the split match, from an interval and from an aggregate.
        check("{ p(1..9) }. q(N,X,Y) :- N = 1..3, p(X), p(Y), X*N < Y. :- N = #count{ X : p(X) }, p(Y), p(Z), N < Y+Z.")
    }

    test("aggregates that assign a variable before or after the split match") {
        check("p(1..9). { q(1..3) }. :- N = #count{ M : q(M) }, p(X), p(Y), X+Y > N+15.").second shouldBeGreaterThan 0
        check("p(1..9). { q(1..3) }. r(X,Y) :- N = #count{ M : q(M) }, p(X), p(Y), X+Y > N+15.").second shouldBeGreaterThan 0
        // The variable also occurs in the elements: it is global there, so it does not assign but
        // compares, with elements of its own for each value (issue #26).
        check("p(1..9). { q(1..3) }. :- p(N), N = #count{ N : q(N) }, p(X), p(Y), X+Y > N+15.").second shouldBeGreaterThan 0
        check("p(1..9). { q(1..9) }. r(X,N) :- p(X), p(N), N = #count{ N : q(N); M : q(M), M < X }, X+N > 10.").second shouldBeGreaterThan 0
        // Grounding the elements numbers the atoms d(Z,Z), which no rule has derived yet.
        check("{ r(1..5,1..5) }. d(X,N) :- r(X,Y), N = #count{ Z : r(X,Z), not d(Z,Z) }, N > 1, Y < 3.").second shouldBeGreaterThan 0
        check("{ r(1..5,1..5) }. d(Y,X) :- r(X,Y), N = #count{ Z : r(Z,X), not d(Z,9) }, r(Y,N), not d(N,N).").second shouldBeGreaterThan 0
    }

    test("recursive aggregates, probed or emitted first, and conditional choice elements (review of #24)") {
        // Each program has rules with positive recursive aggregates (probed) and others in the same
        // component (emitted first, their dependencies read from their ground rules).
        val programs = listOf(
            "d(1..30). {q(X):s(X)} :- d(X), #count{Y:q(Y)} >= 0. s(X) :- d(X), #count{Y:q(Y), Y = X} > 0.",
            "d(1..30). {q(X):s(X)} :- d(X), not #count{Y:q(Y)} > 50. s(X) :- d(X), #count{Y:q(Y), Y <= X} > 2.",
            "d(1..30). {q(X):s(X), not t(X); r(X):q(X)} :- d(X), #count{Y:q(Y);Y:r(Y)} >= 0. s(X) :- d(X), #sum{1,Y:r(Y), Y < X} > 0. {t(X)} :- d(X).",
            "d(1..40). p(X,Y) :- d(X), d(Y), X < Y, not #count{Z : s(Z), Z < 3} > 5. s(X) :- p(X,Y), Y = X + 1. s(1) :- t. t :- #count{X : s(X)} > 3.",
        )
        for (program in programs) check(program).second shouldBeGreaterThan 0
    }

    test("rules whose heads have atoms of several components, with recursive aggregates (issue #32)") {
        val programs = listOf(
            "d(1..30). a(X) | q(X) :- d(X), #count{Y : b(Y), Y >= X} >= 1. b(X) :- a(X). s(X) :- b(X), #count{Y : s(Y)} >= 1. q(X) :- s(X). {b(7)}.",
            "d(1..30). {a(X); q(X,Y)} :- d(X), d(Y), Y < X, #sum{Z : b(Z), Z <= Y} > 1. b(X) :- a(X). s(X) :- b(X), #max{Y : s(Y)} >= X. q(X,X) :- s(X). {b(3)}.",
        )
        for (program in programs) check(program).second shouldBeGreaterThan 0
    }

    test("aggregates compared with a variable that also occurs in their elements, recursive or not (issue #26)") {
        val programs = listOf(
            "d(1..40). {q(X)} :- d(X), X \\ 3 != 0. p(X) :- d(X), X = #count{ a : q(X); Y : q(Y), Y < X, Y > X - 5 }.",
            "d(1..40). {q(X)} :- d(X). :- d(X), d(Z), X < Z, Z < X + 4, #count{ Y : q(Y), X <= Y, Y <= Z } = Z - X.",
            "d(1..40). q(1). q(X) :- d(X), #count{ Y : q(Y), Y < X, Y > X - 3; a : q(X) } = 1.",
            "d(1..30). q(1). {r}. q(X) :- d(X), r, #sum{ Y : q(Y), Y < X; 1,k : q(X) } >= X.",
            "d(1..30). q(1). {r(X)} :- d(X). q(X) :- d(X), r(X), X - 1 <= #max{ Y : q(Y), Y < X; 0 : q(X) } <= X.",
        )
        for (program in programs) check(program).second shouldBeGreaterThan 0
    }

    test("choice elements with conditions, grounded as rules of their own (issue #25)") {
        val programs = listOf(
            // Recursion through the conditions; an unconditional element stays in the choice rule.
            "d(1..30). s(1). { q(X) : s(X); r(X,Y) : d(Y), Y < X, s(Y); w(X) } :- d(X). s(X+1) :- q(X), d(X+1).",
            // A negative literal in a condition, and elements in different components.
            "d(1..30). t(1). { p(X,Y) : t(X), d(Y), not u(Y); v(X) : d(X) } :- d(X). t(Y) :- p(X,Y), X < Y. u(Y) :- p(X,Y), v(Y), X > Y + 20.",
            // Bounds, and a recursive aggregate: the condition is derived backwards, one atom in each round.
            "d(1..30). s(30). 1 { q(X) : s(X); r(X) : d(X), not s(X) } 2 :- d(X), #count{ Y : q(Y) } >= 0. s(X-1) :- q(X), d(X), X > 1.",
            // Recursive assignments in the body (issue #26's pruning), conditions derived through them.
            "d(0..30). s(0). { r(X) : s(X); q(X) : r(X) } :- X = #max{ A : q(A); 0 }, X <= 25, #count{ B : r(B) } >= X. s(X+1) :- q(X), d(X+1).",
            // An aggregate compared with a global variable that occurs in its elements, and a body solved for X.
            "d(1..30). q(1). { p(X) : q(X); r(X) : t(X) } :- d(X), #count{ a : q(X); Y : q(Y), Y < X, Y > X - 4 } >= 1. t(X) :- p(X). q(X+1) :- r(X), d(X+1). { u(X) : q(X), t(X-1) } :- d(X-1).",
            // More aggregate elements than the memo of their evaluations holds, in plans for new condition atoms.
            "d(1..200). e(1..3000). {s(1..300)}. r(0). t(1..3). r(T) :- t(T), p(_,0). r(T) :- t(T), q(_,0). " +
                "{ p(X,Y) : r(Y) } :- d(X), #count{ Z : s(Z), Z < X+100 } > 0. { q(X,Y) : r(Y) } :- e(X), N = #count{ Z : s(Z), Z < X+1, Z > X-3 }, N > 1.",
        )
        for (program in programs) check(program).second shouldBeGreaterThan 0
    }

    test("the first error in program order is reported") {
        val facts = "n(1..40). w(X,X) :- n(X), X != 25. w(25,a). v(X,X) :- n(X), X != 24. v(24,b)."
        check("$facts :~ n(X), n(Y), w(X,W), X < Y. [W@1,X,Y]").first shouldBe
            ground("$facts :~ n(X), n(Y), w(X,W), X < Y. [W@1,X,Y]", GroundParallelism())
        check("$facts :~ n(X), w(X,W), v(X,V). [W@V,X]").first.startsWith("error: ") shouldBe true
        // Grounding the aggregate fails for X = 24, the weight for X = 25, and the other way round.
        check("$facts { c(1..3) }. :~ n(X), w(X,W), v(X,V), #max{ Y : c(Y) } < V. [W@1,X]").first.startsWith("error: ") shouldBe true
        check("$facts { c(1..3) }. :~ n(X), w(X,W), v(X,V), #max{ Y : c(Y) } < W. [V@1,X]").first.startsWith("error: ") shouldBe true
    }

    test("random programs: the same ground program on several threads") {
        var grounded = 0
        var splits = 0
        val features = HashMap<String, Int>()
        for (seed in 0 until 1500) {
            val program = RandomProgram(Random(seed)).text()
            val (text, split) = check(program)
            splits += split
            if (text.startsWith("error")) continue
            grounded++
            for (f in listOf("#external", ";", "#count", "|", "{", ":~", "not ", "__agg", "#sum")) if (f in program || f in text) features.merge(f, 1, Int::plus)
        }
        // The generator must not degenerate into programs that are rejected or miss a feature.
        grounded shouldBeGreaterThan 900
        splits shouldBeGreaterThan 5000
        for ((feature, count) in features) withClue("$feature in $features") { count shouldBeGreaterThan 10 }
        features.size shouldBe 9
    }

    /**
     * The answer sets of [program] in the order found (at most [models]), each with its atoms in the
     * order of their numbers and its cost, solved on one thread; or the error message.
     */
    fun answerSets(program: String, parallelism: GroundParallelism, models: Int = 100): List<String> =
        either {
            solvePipeline(parseProgram(program), emptyList(), SolveOptions(models = models), ObjectContext.EMPTY, parallelism = parallelism)
                .use { answers -> answers.map { a -> a.atoms.joinToString(" ") + " cost " + a.cost.joinToString(" ") { "${it.value}@${it.level}" } }.toList() }
        }.fold({ listOf("error: ${it.message}") }, { it })

    /** Solves [program] with one grounding thread and with several: the same answer sets in the same order. */
    fun checkAnswerSets(program: String): Int {
        val expected = answerSets(program, GroundParallelism())
        val splits = listOf(eager(2), eager(3, partWork = 7, budget = 96, total = 160), eager(8, adaptive = true)).map { parallelism ->
            val actual = answerSets(program, parallelism)
            withClue("${parallelism.threads} threads, parts of ${parallelism.partWork}\n$program") { actual shouldBe expected }
            parallelism.splits
        }
        return splits.sum()
    }

    test("answer sets: the same, in the same order, for examples and random programs") {
        val directory = File(checkNotNull(ParallelGroundingSpec::class.java.getResource("/examples")).toURI())
        val examples = directory.listFiles().orEmpty().filter { it.name.endsWith(".lp") && !it.name.endsWith(".instance.lp") }.sortedBy { it.name }
        for (encoding in examples) {
            val instance = File(directory, encoding.name.removeSuffix(".lp").replace("chromatic_number", "graph_coloring") + ".instance.lp")
            withClue(encoding.name) { checkAnswerSets(encoding.readText() + "\n" + if (instance.exists()) instance.readText() else "") shouldBeGreaterThan 0 }
        }
        var solved = 0
        var splits = 0
        for (seed in 0 until 400) {
            val program = RandomProgram(Random(seed)).text()
            splits += checkAnswerSets(program)
            if (answerSets(program, GroundParallelism(), models = 1).none { it.startsWith("error") }) solved++
        }
        solved shouldBeGreaterThan 250
        splits shouldBeGreaterThan 1000
    }

    test("solving with grounding threads but one solver thread: the same answer sets in the same order") {
        // Large enough to be split with the default thresholds.
        val program = sections("/grounding/bench.cases").getValue("bench-coloring").replace("#const n = 100.", "#const n = 1000.")
        val parallelism = GroundParallelism(8)
        val expected = answerSets(program, GroundParallelism(), models = 5)
        expected.size shouldBe 5
        answerSets(program, parallelism, models = 5) shouldBe expected
        parallelism.splits shouldBeGreaterThan 0
        // Through the public options, which ground on 2 or 8 threads and solve on one.
        fun answers(options: SolveOptions): List<String> =
            kasp { Kasp.solve(program, options) }.use { all -> all.map { a -> a.atoms.joinToString(" ") + " cost " }.toList() }
        for (threads in listOf(2, 8)) answers(SolveOptions(models = 5, groundingThreads = threads)) shouldBe expected
        groundingThreads().shouldBeEmpty()
    }

    test("command line: --ground with -t gives the same text, also for included files") {
        val directory = Files.createTempDirectory("kasp-ground").toFile()
        try {
            File(directory, "graph.lp").writeText("node(1..600). edge(X,Y) :- node(X), node(Y), X < Y, (X*7919 + Y*104729) \\ 600 < 4.\n")
            val main = File(directory, "main.lp").apply { writeText("#include \"graph.lp\".\n{ in(X) } :- node(X).\n:- edge(X,Y), in(X;Y).\n") }
            fun output(threads: Int): String {
                val out = ByteArrayOutputStream()
                run(Command(files = listOf(main.path), ground = true, threads = threads), PrintStream(out, true), System.err) { "" } shouldBe 0
                return out.toString()
            }
            val expected = output(1)
            expected.lines().size shouldBeGreaterThan 1200
            for (threads in listOf(2, 4, 16)) (output(threads) == expected) shouldBe true
        } finally {
            directory.deleteRecursively()
        }
    }

    test("solving with several threads grounds the same program, and leaves no grounding threads") {
        val program = "node(1..700). edge(X,Y) :- node(X), node(Y), X < Y, (X*7919 + Y*104729) \\ 700 < 2. { in(X) : node(X) } 1. :- edge(X,Y), in(X), in(Y)."
        fun statistics(threads: Int): Pair<Long, Long> {
            val monitor = SolveMonitor()
            kasp { Kasp.solve(program, SolveOptions(models = 1, monitor = monitor, threads = threads)) }.use { it.toList().size shouldBe 1 }
            return (monitor.statistics() as Some).value.let { it.groundAtoms to it.groundRules }
        }
        statistics(4) shouldBe statistics(1)
        groundingThreads().shouldBeEmpty()
    }

    test("an error is raised about as soon as on one thread, and the grounding threads end with it") {
        // The weight of the first instance is not a number. On one thread that is the end; on several,
        // the other parts each have millions of instances, which nobody wants once the error is known.
        val program = "n(1..3000). w(1,a). w(X,X) :- n(X), X > 1. :~ n(Y), n(Z), n(U), w(Y,W). [W@1,Y,Z,U]"
        fun error(threads: Int): String? = runCatching {
            kasp { Kasp.solve(program, SolveOptions(models = 1, threads = threads)) }.use { it.toList() }
        }.exceptionOrNull()?.message
        val expected = error(1)
        expected shouldContain "weight of weak constraint is not an integer"
        for (threads in listOf(2, 8)) {
            val start = System.nanoTime()
            error(threads) shouldBe expected
            withClue("$threads threads") { (System.nanoTime() - start) / 1_000_000 shouldBeLessThan 5_000 }
            groundingThreads().shouldBeEmpty()
        }
    }

    test("an error is raised about as soon as on one thread, also when the other parts loop over long intervals") {
        // Each instance after the first loops over 300,000 values of Z, without visiting a candidate
        // of a match: the parts must look at their flag in that loop too.
        val program = "q(1..400000). n(a,1). n(Y,Y) :- q(Y). :~ n(Y,K), Z = K..K+300000, Z < K+1. [Y@1,Y,Z]"
        fun error(threads: Int): String? = runCatching {
            kasp { Kasp.solve(program, SolveOptions(models = 1, threads = threads)) }.use { it.toList() }
        }.exceptionOrNull()?.message
        val expected = error(1)
        expected shouldContain "weight of weak constraint is not an integer"
        for (threads in listOf(2, 8)) {
            val start = System.nanoTime()
            error(threads) shouldBe expected
            withClue("$threads threads") { (System.nanoTime() - start) / 1_000_000 shouldBeLessThan 5_000 }
            groundingThreads().shouldBeEmpty()
        }
    }

    test("a dense join with cheap instances: parts hold a bounded number of them, in a small heap") {
        // Nearly every combination is an instance, with a head that is certain already: splitting gains
        // nothing, and buffering a part's instances used to need more memory than the whole program.
        val file = Files.createTempFile("kasp-dense", ".lp").toFile()
        try {
            file.writeText("n(1..n). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.\n")
            val expected = ground(file.readText(), GroundParallelism(), constants("n" to 300))
            for (threads in listOf(8, 3)) {
                val (status, output) = commandLine("64m", "--ground", "-c", "n=300", "-t", "$threads", file.path)
                withClue("$threads threads") {
                    status shouldBe 0
                    (output.trimEnd() == expected.trimEnd()) shouldBe true
                }
            }
        } finally {
            file.delete()
        }
        // The same in this JVM, with parts split by force, of one candidate of n(Y) and at most 16 words.
        val parallelism = eager(4, partWork = 50, budget = 16)
        ground("n(1..40). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.", parallelism) shouldBe
            ground("n(1..40). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.", GroundParallelism())
        parallelism.incompleteParts shouldBeGreaterThan 0
        // By default the split ends after the first part, which this thread grounds itself.
        val adaptive = GroundParallelism(4)
        ground("n(1..80). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.", adaptive) shouldBe
            ground("n(1..80). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.", GroundParallelism())
        adaptive.splits shouldBe 1
    }

    test("constraints with large aggregates: a part is charged the size of its rules, in a small heap") {
        // Each ground rule has an aggregate of k elements. Charged 48 words each, the parts ahead held
        // more than the heap with 8 threads, while one thread needs less than half of it.
        val text = "q(1..n). { p(1..k) }. :- q(Y), q(Z), Z <= Y \\ 20, Z >= Y \\ 20, #count{ X : p(X), X != Z } > 3.\n"
        val file = Files.createTempFile("kasp-aggregates", ".lp").toFile()
        try {
            file.writeText(text)
            val expected = ground(text, GroundParallelism(), constants("n" to 2000, "k" to 3000))
            val (status, output) = commandLine("64m", "--ground", "-c", "n=2000", "-c", "k=3000", "-t", "8", file.path)
            status shouldBe 0
            (output.trimEnd() == expected.trimEnd()) shouldBe true
        } finally {
            file.delete()
        }
        // In this JVM: rules of some 2,000 words, in parts that may hold 1,000 or, all together, 5,000.
        val expected = ground(text, GroundParallelism(), constants("n" to 200, "k" to 100))
        for (parallelism in listOf(eager(4, partWork = 2000, budget = 1000), eager(4, partWork = 2000, total = 5000), GroundParallelism(4, minWork = 0, budget = 5000))) {
            ground(text, parallelism, constants("n" to 200, "k" to 100)) shouldBe expected
            parallelism.incompleteParts shouldBeGreaterThan 0
        }
    }

    test("a plan too deep to compile on the stack of the other threads: grounded as on one thread") {
        // Compiling the plan of the constraint for another thread recurses once per level of f(...).
        val deep = "f(".repeat(3_000) + "X" + ")".repeat(3_000)
        val program = "n(1..40). q(X,$deep) :- n(X). :- n(X), n(Y), q(X,$deep), X < Y, X+Y = 41."
        fun ground(parallelism: GroundParallelism): Any =
            either { Grounder.ground(CoreRewriter.rewrite(parseProgram(program)), emptyList(), parallelism) }
                .fold({ it.message }, { Triple(it.atoms, it.rules, it.certain.toList()) })
        val parallelism = GroundParallelism(4, minWork = 0, partWork = 5, adaptive = false, stackSize = 200_000)
        var same: Boolean? = null
        val thread = Thread(null, { same = ground(GroundParallelism()).let { it is Triple<*, *, *> && it == ground(parallelism) } }, "deep", 1L shl 30)
        thread.start()
        thread.join()
        same shouldBe true
        parallelism.failedParts shouldBeGreaterThan 0
        groundingThreads().shouldBeEmpty()
    }

    test("terms nested too deep for the stack of the other threads: grounded as on one thread") {
        // Hashing f(f(...)) recurses once per level: looking up b(X) for the deepest X overflows the stack
        // of the other threads (made small here, as a JVM's default can be smaller than a caller's stack),
        // but not that of this one. Such a part is grounded again on this thread.
        // The text of the ground program would be quadratic in the depth: compare the atoms and rules.
        val depth = 5_000
        val program = "a(0,0). a(f(X),K+1) :- a(X,K), K < $depth. b(X) :- a(X,_). q(K) :- a(X,K), b(X)."
        fun ground(parallelism: GroundParallelism): Any =
            either { Grounder.ground(CoreRewriter.rewrite(parseProgram(program)), emptyList(), parallelism) }
                .fold({ it.message }, { Triple(it.atoms, it.rules, it.certain.toList()) })
        val parallelism = GroundParallelism(4, minWork = 0, partWork = 500, adaptive = false, stackSize = 200_000)
        var same: Boolean? = null
        val thread = Thread(null, { same = ground(GroundParallelism()).let { it is Triple<*, *, *> && it == ground(parallelism) } }, "deep", 1L shl 30)
        thread.start()
        thread.join()
        same shouldBe true
        parallelism.failedParts shouldBeGreaterThan 0
    }

    test("ordered tasks: results in order, the first failure when it is due, nothing running after") {
        val running = AtomicInteger()
        fun <T> counted(compute: () -> T): T {
            running.incrementAndGet()
            try {
                return compute()
            } finally {
                running.decrementAndGet()
            }
        }
        OrderedTasks(4).use { tasks ->
            val consumed = ArrayList<Int>()
            tasks.forEachInOrder(500, compute = { i, _ -> if (i % 37 == 0) Thread.sleep(1); i * i }, consume = { consumed += it; true }) shouldBe 500
            consumed shouldBe List(500) { it * it }

            // The tasks after 20 wait until they are no longer wanted: they occupy all other threads, so
            // the calling thread computes task 20 itself, and its failure ends them.
            consumed.clear()
            val started = CopyOnWriteArrayList<Int>()
            shouldThrow<IllegalStateException> {
                tasks.forEachInOrder(
                    500,
                    compute = { i, batch ->
                        counted {
                            started += i
                            check(i != 20 && i != 25) { "task $i" }
                            while (i > 20 && !batch.stopped) Thread.sleep(1)
                            i
                        }
                    },
                    consume = { consumed += it; true },
                )
            }.message shouldBe "task 20"
            running.get() shouldBe 0
            consumed shouldBe List(20) { it }
            (started.max() < 100) shouldBe true

            // Consuming can end early too.
            consumed.clear()
            tasks.forEachInOrder(
                500,
                compute = { i, batch -> counted { while (i > 10 && !batch.stopped) Thread.sleep(1); i } },
                consume = { consumed += it; it < 10 },
            ) shouldBe 11
            running.get() shouldBe 0
            consumed shouldBe List(11) { it }

            // The calling thread's interrupt is kept, and does not end the work.
            consumed.clear()
            val caller = Thread.currentThread()
            caller.interrupt()
            tasks.forEachInOrder(50, compute = { i, _ -> if (Thread.currentThread() !== caller) Thread.sleep(1); i }, consume = { consumed += it; true })
            Thread.interrupted() shouldBe true
            consumed shouldBe List(50) { it }
        }
        groundingThreads().shouldBeEmpty()
    }
})

/**
 * Random programs with recursion, negation, disjunctions, choices, pools, intervals, external atoms,
 * weak constraints and aggregates (also recursive ones). Most are safe. The terms stay finite:
 * arithmetic in recursive heads is taken modulo a constant, function terms only go to a predicate that
 * no body uses, and so does the value of an aggregate over atoms that may be recursive.
 */
internal class RandomProgram(private val r: Random) {
    private val size = r.nextInt(3, 8)
    private val arity = List(6) { r.nextInt(1, 3) }
    private val variables = listOf("X", "Y", "Z", "W")

    private fun <T> one(vararg options: T): T = options[r.nextInt(options.size)]
    private fun chance(percent: Int) = r.nextInt(100) < percent

    fun text(): String = buildString {
        appendLine("n(1..$size).")
        repeat(r.nextInt(2, 12)) { appendLine("e(${r.nextInt(size) + 1},${r.nextInt(size) + 1}).") }
        appendLine("s(a;f(2);\"x\";3;f(g(1))).")
        if (chance(70)) appendLine("{ p0(${if (arity[0] == 1) "X" else "X,Y"}) : e(X,Y) }.")
        if (chance(40)) appendLine("#external p1(${if (arity[1] == 1) "X" else "X,Y"}) : e(X,Y), ${one("X < 4", "not p2(${List(arity[2]) { "X" }.joinToString(",")})")}. [${one("true", "false", "free", "release")}]")
        repeat(r.nextInt(3, 9)) { appendLine(rule()) }
    }

    private fun rule(): String {
        val kind = r.nextInt(12)
        val recursive = kind !in 3..6
        val body = ArrayList<String>()
        val bound = LinkedHashSet<String>()
        repeat(r.nextInt(1, 4)) { body += positive(bound) }
        if (chance(15)) variables.firstOrNull { it !in bound }?.let { v ->
            body.add(r.nextInt(body.size + 1), "$v = ${one("1..3", "(1;3)", if (recursive) "#count{ A : e(A,_) }" else "#count{ A : ${element()} }", if (recursive) "#sum{ A,B : e(A,B) }" else "#sum{ A,B : e(A,B), ${element()} }")}")
            bound += v
        }
        fun term() = if (bound.isEmpty() || chance(10)) "${r.nextInt(1, size + 1)}" else bound.random(r)
        if (chance(45)) body += "${term()} ${one("<", "!=", "<=", "=", ">")} ${term()}${one("", "+1", "*2")}"
        if (chance(35)) body += "not ${atom { term() }}"
        if (chance(40)) body += aggregate(::term)
        body.shuffle(r)
        val text = body.joinToString(", ")
        fun head() = atom { if (chance(15)) "(${term()}+${term()})\\$size" else if (chance(6)) "(${term()};${term()})" else term() }
        return when (kind) {
            0 -> "${head()} | ${head()} :- $text."
            1 -> "{ ${head()} } :- $text."
            2 -> "${one("", "1 ")}{ ${atom { if (chance(50)) "A" else term() }} : e(A,_)${one("", ", A > 1", ", not n(A+3)")} }${one("", " 2")} :- $text."
            3, 4 -> ":- $text."
            5 -> ":~ $text. [${if (chance(60)) "1" else term()}@${one("1", "2")},${term()}]"
            6 -> "o(f(${term()}),${term()}) :- $text."
            else -> "${head()} :- $text."
        }
    }

    private fun positive(bound: MutableSet<String>): String {
        fun v() = (if (bound.isNotEmpty() && chance(50)) bound.random(r) else variables.random(r)).also { bound += it }
        return when (r.nextInt(10)) {
            0, 1 -> "n(${v()})"
            2, 3, 4 -> "e(${v()},${v()})"
            5 -> one("s(${v()})", "s(f(${v()}))")
            else -> atom { if (chance(8)) "${r.nextInt(1, size + 1)}" else if (chance(8)) "_" else v() }
        }
    }

    private fun atom(term: () -> String): String {
        val p = r.nextInt(arity.size)
        return "p$p(${List(arity[p]) { term() }.joinToString(",")})"
    }

    /** A condition that binds A. */
    private fun element(): String {
        val p = r.nextInt(arity.size)
        return if (arity[p] == 1) "p$p(A)" else one("p$p(A,_)", "p$p(A,A)", "p$p(C,A), not n(C+2)")
    }

    private fun aggregate(term: () -> String): String =
        one("", "", "", "not ") + one("#count", "#count", "#sum", "#max", "#min") +
            "{ A${one("", ",1")} : ${element()}${one("", ", A != ${term()}", ", n(A)")} } ${one(">=", ">=", ">", "<", "<=", "=", "!=")} ${r.nextInt(0, 4)}"
}
