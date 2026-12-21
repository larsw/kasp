package io.kasp

import arrow.core.Either
import arrow.core.raise.either
import io.kasp.ground.CoreRewriter
import io.kasp.ground.GroundParallelism
import io.kasp.ground.Grounder
import io.kasp.solve.SatTuning
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import kotlin.random.Random

/**
 * A session must give the answer sets, optima and costs of its whole program solved from scratch, with
 * the assumptions as constraints: random programs, added in random pieces, with solves in between
 * whose answer sets are read at once, in turns with later calls, or only in part. Most of a later layer of
 * rules defines predicates of its own, so that additions of every kind occur: those that a kept solver
 * goes on with, and those that need a new one. The same holds with values assigned to external atoms: from
 * scratch, they are those of the declarations.
 */
@OptIn(ExperimentalKotest::class)
internal class SessionDifferentialSpec : FunSpec({

    /** At most this many answer sets are compared; calls with more are left out. */
    val limit = 150

    fun cost(a: AnswerSet) = a.cost.filter { it.value != 0L }.joinToString(" ", " cost ") { "${it.value}@${it.level}" }

    /** The answer sets of [text] in which [assumed] hold, solved from scratch; or the error. */
    fun scratch(text: String, assumed: List<String>, options: SolveOptions): Either<KaspError, List<String>> = either {
        val constraints = assumed.map { if (it.startsWith("not ")) ":- ${it.removePrefix("not ")}." else ":- not $it." }
        val program = parseProgram(text + constraints.joinToString("\n", "\n"))
        solvePipeline(program, emptyList(), options.copy(models = limit, threads = 1), ObjectContext.EMPTY).map { "$it${cost(it)}" }.toList()
    }

    /** A call whose answer sets are not all read yet. */
    class Reading(val clue: String, val answers: AnswerSets, val expected: List<String>, val shares: Boolean) {
        val iterator = answers.iterator()
        val found = ArrayList<String>()
        var search = 0

        /** Whether the solver held the answer set of this call when it moved on to a larger program. */
        var handedOver = false

        /** Reads up to [n] more; when there are none left, the call must have given each expected answer set once. */
        fun read(n: Int): Boolean {
            repeat(n) {
                if (!iterator.hasNext()) {
                    withClue(clue) { found.sorted() shouldBe expected.sorted() }
                    return true
                }
                found += iterator.next().let { "$it${cost(it)}" }
            }
            return false
        }
    }

    val counts = HashMap<String, Int>()
    fun count(what: String, n: Int = 1) = counts.merge(what, n, Int::plus)

    val external = Regex("#external (\\w+)\\(([\\w,]+)\\) : (.*)\\. \\[(\\w+)]")

    /**
     * [text] with the values [assigned], `null` for free: each declaration of such an atom first has one for this
     * atom only, with that value, and the first declaration of an atom gives its value.
     */
    fun withValues(text: String, assigned: Map<Atom, Boolean?>): String = assigned.entries.joinToString("") { (atom, value) ->
        text.lines().mapNotNull(external::matchEntire).map { it.destructured }.filter { (p, args) -> p == atom.predicate && args.split(",").size == atom.args.size }
            .joinToString("") { (p, args, conditions) ->
                val same = args.split(",").zip(atom.args) { x, value -> "$x = $value" }.joinToString()
                "#external $p($args) : $conditions, $same. [${value ?: "free"}]\n"
            }
    } + text

    /** Whether [atom] is external in [text]: whether it is a fact with the value true, and none with the value false. */
    fun isExternal(text: String, atom: Atom): Boolean {
        fun fact(value: Boolean): Boolean {
            val gp = kasp { Grounder.ground(CoreRewriter.rewrite(parseProgram(withValues(text, mapOf(atom to value)))), emptyList()) }
            return gp.ids[atom]?.let { gp.certain[it] } == true
        }
        return fact(true) && !fact(false)
    }

    fun run(seed: Long, assigning: Boolean = false) {
        val r = Random(seed)
        val tuning = listOf(SatTuning.DEFAULT, NO_GLUE, NO_GLUE_GLUCOSE).random(r)
        val parallelism = if (r.nextBoolean()) GroundParallelism() else GroundParallelism(3, minWork = 0, partWork = 2, adaptive = false)
        val extra = listOf("e(1,${r.nextInt(1, 10)}).", "n(9).", "p1(1,2).", "p2(2).", "x(X) :- p0(X), not p3(X).", "{ x(X) } :- n(X), X < 3.", ":- x(1), not x(2).")
        // Constraints that a later definition of y changes, and nothing else does.
        val late = listOf("{ y(X) } :- n(X), X < 3.", ":- not y(1).", ":- not y(2), y(1).", ":- #count{ X : y(X) } < 2.", ":- #count{ X : y(X) } > 1.", ":- y(X), not y(X+1).")
        val layered = layeredProgram(r) + extra.shuffled(r).take(r.nextInt(4)) + if (r.nextInt(3) == 0) late.shuffled(r).take(r.nextInt(2, 4)) else emptyList()
        // External atoms: those of later layers, x and y, which rules may define, and two that only bodies have.
        val externals = if (!assigning) emptyList() else {
            val declarations = listOf("x(X) : n(X), not p0(X)", "x(X) : n(X), X < 4", "y(X) : n(X)", "z(X) : n(X), X > 1", "u(X) : n(X), not z(X), not v(X)").shuffled(r).take(r.nextInt(2, 5))
            declarations.map { "#external $it. [${listOf("true", "false", "false", "free", "release").random(r)}]" } +
                listOf(
                    "o(X) :- p0(X), z(X).", "{ w(X) } :- n(X), not z(X), X < 4.", ":- z(X), x(X), X < 3.", "z(X) :- p0(X), u(X).", "1 { z(X) } :- z(X), n(X).",
                    "{ z(X) } :- z(X).", ":~ z(X), not u(X). [X@1,X]", "x(X) | w(X) :- u(X), X < 3.", "v(X) :- p0(X).", "v(2).", "u(X) :- z(X-1), not v(X-1).",
                    "w(N) :- N = #count{ X : z(X) }.", "z(3).", "u(2) :- not v(2).",
                ).shuffled(r).take(r.nextInt(2, 7))
        }
        val assigned = HashMap<Atom, Boolean?>()
        val declared = layered + externals
        val statements = if (r.nextInt(4) == 0 || assigning && r.nextBoolean()) declared.shuffled(r) else declared
        var text = ""
        val session = kasp { AspSession.open(AspModule(), SolveOptions(), tuning, parallelism) }
        val open = ArrayList<Reading>()
        var searches = 0
        var pending = statements
        while (pending.isNotEmpty()) {
            val increment = pending.take(r.nextInt(1, 5)).joinToString("\n")
            pending = pending.drop(increment.lines().size)
            val next = "$text\n$increment"
            val expected = scratch(withValues(next, assigned), emptyList(), SolveOptions(optimization = Optimization.IGNORE))
            val hadEngine = session.hasEngine
            val extensions = session.extensions
            val added = either { session.add(increment) }
            withClue("seed $seed\n$next") { added.isLeft() shouldBe expected.isLeft() }
            if (added.isRight()) text = next else count("errors")
            if (added.isRight() && hadEngine) count(if (session.hasEngine) "kept engine" else "new engine")
            if (added.isRight() && hadEngine && session.hasEngine) open.filter { it.shares && it.found.size == 1 && it.search == searches }.forEach { it.handedOver = true }
            if (added.isRight()) count(if (session.extensions > extensions) "extended grounder" else "new grounder")
            count("void", assigned.keys.count { !isExternal(text, it) })
            fun assign() {
                val signatures = text.lines().mapNotNull(external::matchEntire).map { it.destructured }.map { (p, args) -> p to args.split(",").size }.filter { it.second == 1 || r.nextInt(4) == 0 } + ("n" to 1)
                val (predicate, arity) = signatures.random(r)
                val atom = Atom(predicate, List(arity) { Term.Num(r.nextLong(1, 5)) })
                val value = listOf(true, false, null).random(r)
                val engine = session.hasEngine
                val done = either { if (r.nextBoolean()) session.assign(atom, value) else session.assign("$atom", value) }
                withClue("seed $seed, $atom = $value\n$text") {
                    done.isRight() shouldBe isExternal(text, atom)
                    session.hasEngine shouldBe engine
                }
                if (done.isRight()) assigned[atom] = value
                count(if (done.isLeft()) "refused" else if (engine) "assigned with an engine" else "assigned")
            }
            if (assigning) repeat(r.nextInt(3)) { assign() }
            // Atoms to assume: those of some answer sets, and a few that may not exist.
            val atoms = scratch(withValues(text, assigned), emptyList(), SolveOptions(optimization = Optimization.IGNORE)).getOrNull().orEmpty()
                .flatMap { it.substringBefore(" cost ").split(" ") }.filter { it.isNotEmpty() }.distinct() + listOf("p1(1)", "p2(1,2)", "x(1)", "none(1)")
            repeat(r.nextInt(1, 5)) {
                if (assigning && r.nextBoolean()) assign()
                val assumed = List(maxOf(0, r.nextInt(-1, 4))) { (if (r.nextBoolean()) "not " else "") + atoms.random(r) }
                val threads = if (r.nextInt(6) == 0) 3 else 1
                val options = SolveOptions(
                    optimization = if (r.nextInt(3) == 0) Optimization.IGNORE else Optimization.OPTIMAL,
                    optimizationStrategy = OptimizationStrategy.entries.random(r),
                    threads = threads,
                )
                val all = kasp { scratch(withValues(text, assigned), assumed, options).bind() }
                val clue = "seed $seed, assuming $assumed, assigned $assigned, $options\n$text"
                // One answer set: any of those expected, and none only if there is none.
                val one = kasp { session.solve(assumed.joinToString(), options.copy(models = 1)) }.map { "$it${cost(it)}" }.toList()
                searches++
                withClue(clue) { if (all.isEmpty()) one.shouldBeEmpty() else (one.single() in all || all.size == limit) shouldBe true }
                count("first answer sets")
                // Reading on takes the solver over, so that the next addition finds none.
                if (all.size == limit || r.nextInt(3) > 0) return@repeat
                val reading = Reading(clue, kasp { session.solve(assumed.joinToString(), options) }, all, shares = threads == 1 && ":~" !in text)
                val done = reading.read(if (r.nextBoolean()) 1000 else r.nextInt(1, 3))
                reading.search = ++searches
                count("answer sets", all.size)
                if (":~" in text) count("with weak constraints")
                if (assumed.isNotEmpty() && all.isNotEmpty()) count("under assumptions")
                if (threads > 1) count("on several threads")
                count("compared")
                if (assigned.isNotEmpty()) count("compared with values")
                if (!done) open += reading
            }
            // Go on with an earlier call, end it, or leave it.
            for (reading in open.shuffled(r).take(r.nextInt(3))) {
                when (r.nextInt(4)) {
                    0 -> reading.answers.close()
                    else -> {
                        if (reading.shares && reading.found.size == 1) count(if (reading.handedOver) "handed over" else if (reading.search == searches) "taken over" else "moved on")
                        reading.read(1000) shouldBe true
                    }
                }
                open -= reading
            }
        }
        open.forEach { if (it.shares && r.nextBoolean()) it.read(1000) shouldBe true else it.answers.close() }
    }

    /** The generator must not degenerate, and every way through the session must be taken. */
    fun counted(vararg least: Pair<String, Int>) {
        for ((what, n) in least) withClue("$what in $counts") { (counts[what] ?: 0) shouldBeGreaterThan n }
        counts.clear()
    }

    test("random programs in random pieces, with values assigned to external atoms: as if declared with these values") {
        val config = fuzz(180, 100_000)
        for (i in 0 until config.iterations!!) run(config.seed!! + i, assigning = true)
        counted(
            "assigned with an engine" to 300, "assigned" to 200, "refused" to 500, "void" to 80, "compared with values" to 300, "answer sets" to 4000,
            "with weak constraints" to 200, "on several threads" to 100, "kept engine" to 400, "extended grounder" to 200, "moved on" to 10, "taken over" to 5,
        )
    }

    test("random programs in random pieces: the answer sets, optima and costs of solving from scratch") {
        val config = fuzz(500, 0)
        for (i in 0 until config.iterations!!) run(config.seed!! + i)
        counted(
            "first answer sets" to 8000, "compared" to 2500, "answer sets" to 15_000, "errors" to 50, "with weak constraints" to 500,
            "under assumptions" to 300, "on several threads" to 300, "taken over" to 20, "moved on" to 50, "handed over" to 5, "kept engine" to 1500, "new engine" to 100,
            "extended grounder" to 700, "new grounder" to 1500,
        )
        Thread.getAllStackTraces().keys.filter { it.isAlive && it.name.startsWith("kasp-") }.map { it.name }.shouldBeEmpty()
    }
})

/**
 * Random statements in layers. The predicates `p0` ... in the heads of a later layer are mostly its own
 * (`p10` ...), and in the bodies partly.
 */
internal fun layeredProgram(r: Random): List<String> = (0 until r.nextInt(1, 4)).flatMap { layer ->
    fun rename(text: String, percent: Int) = Regex("p(?=\\d\\()").replace(text) { if (r.nextInt(100) < percent) "p$layer" else "p" }
    val lines = RandomProgram(r).text().lines().filter { it.isNotBlank() }
    if (layer == 0) return@flatMap lines.shuffled(r)
    lines.filterNot { it.startsWith("n(") || it.startsWith("s(") || it.startsWith("e(") && r.nextInt(10) > 0 }.take(5).map { line ->
        val neck = Regex(":[-~]| : ").find(line)?.range?.first ?: line.length
        rename(line.take(neck), 95) + rename(line.drop(neck), 60)
    }.shuffled(r)
}
