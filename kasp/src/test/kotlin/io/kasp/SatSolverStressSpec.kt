package io.kasp

import io.kasp.solve.RestartPolicy
import io.kasp.solve.SatSolver
import io.kasp.solve.SatTuning
import io.kasp.solve.SolverCounters
import io.kasp.solve.Theory
import io.kasp.solve.negLit
import io.kasp.solve.posLit
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.ints.shouldBeLessThan
import io.kotest.matchers.longs.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.checkAll
import kotlin.math.abs
import kotlin.random.Random

/**
 * A CNF over variables `1..vars`; literals are DIMACS-style (negative = negated). On small formulas,
 * models are bit masks, bit `v - 1` for variable `v`, so that sets of them compare quickly.
 */
private class Formula(val vars: Int, val clauses: List<IntArray>) {
    fun satisfiedBy(value: (Int) -> Boolean): Boolean = clauses.all { c -> c.any { l -> value(abs(l)) == (l > 0) } }

    fun satisfiedBy(model: Int): Boolean = clauses.all { c -> c.any { l -> holds(model, l) } }

    /** All models, by brute force (at most 30 variables). */
    fun models(): Set<Int> = (0 until (1 shl vars)).filter(::satisfiedBy).toSet()

    override fun toString(): String = clauses.joinToString(" ∧ ") { c -> c.joinToString(" ∨ ", "(", ")") }
}

private fun holds(model: Int, l: Int): Boolean = (model shr (abs(l) - 1) and 1 == 1) == (l > 0)

private fun literal(vars: Int): Arb<Int> = Arb.bind(Arb.int(1..vars), Arb.boolean()) { v, neg -> if (neg) -v else v }

/**
 * Uniformly random formulas, without edge cases: those of literals and lists would turn many
 * clauses into the units `(1)`, `(-1)`, `(n)` and `(-n)`, so that most formulas were unsatisfiable
 * by propagation alone.
 */
private fun formulas(vars: IntRange, clauseCount: (Int) -> IntRange, length: (Random) -> Int): Arb<Formula> = arbitrary { rs ->
    val r = rs.random
    val n = r.nextInt(vars.first, vars.last + 1)
    val count = clauseCount(n).let { r.nextInt(it.first, it.last + 1) }
    Formula(n, List(count) { IntArray(length(r)) { (r.nextInt(n) + 1) * if (r.nextBoolean()) 1 else -1 } })
}

/** Mostly binary clauses, with some unit and ternary ones; up to twice the 2-SAT threshold of one clause per variable. */
private fun binaryHeavy(vars: IntRange): Arb<Formula> = formulas(vars, { 0..it * 2 }) { r -> BINARY_HEAVY_LENGTHS[r.nextInt(BINARY_HEAVY_LENGTHS.size)] }

private val BINARY_HEAVY_LENGTHS = intArrayOf(1, 2, 2, 2, 2, 2, 2, 2, 3, 3)

/** Random 3-SAT near the hardness peak (about 4.26 clauses per variable). */
private fun random3Sat(vars: IntRange): Arb<Formula> = formulas(vars, { it * 41 / 10..it * 44 / 10 }) { 3 }

/** A plain DPLL search with unit propagation, as an independent reference: whether [f] has a model. */
private fun dpll(f: Formula): Boolean {
    val assign = IntArray(f.vars + 1) // 1 true, -1 false, 0 unassigned
    fun value(l: Int): Int = if (l > 0) assign[l] else -assign[-l]
    fun search(): Boolean {
        val trail = ArrayList<Int>()
        fun undo(): Boolean {
            for (v in trail) assign[v] = 0
            return false
        }
        var changed = true
        while (changed) {
            changed = false
            for (c in f.clauses) {
                var open = 0
                var last = 0
                var satisfied = false
                for (l in c) {
                    when (value(l)) {
                        1 -> satisfied = true
                        0 -> {
                            open++; last = l
                        }
                    }
                }
                if (satisfied) continue
                if (open == 0) return undo()
                if (open == 1) {
                    assign[abs(last)] = if (last > 0) 1 else -1
                    trail += abs(last)
                    changed = true
                }
            }
        }
        // Branch on a literal of a shortest open clause.
        var branch = 0
        var shortest = Int.MAX_VALUE
        for (c in f.clauses) {
            if (c.any { value(it) == 1 }) continue
            val open = c.filter { value(it) == 0 }
            if (open.size < shortest) {
                shortest = open.size; branch = open[0]
            }
        }
        if (branch == 0) return true
        for (l in intArrayOf(branch, -branch)) {
            assign[abs(l)] = if (l > 0) 1 else -1
            if (search()) return true
            assign[abs(l)] = 0
        }
        return undo()
    }
    return search()
}

private fun solverLit(l: Int): Int = if (l > 0) posLit(l) else negLit(-l)

private fun dimacs(lit: Int): Int = if (lit and 1 == 0) lit shr 1 else -(lit shr 1)

private fun SatSolver.load(f: Formula): Boolean {
    repeat(f.vars) { newVar() }
    return f.clauses.all { addClause(it.map(::solverLit).toIntArray()) }
}

/** The model as a bit mask (at most 30 variables). */
private fun SatSolver.model(vars: Int): Int = (1..vars).filter(::modelValue).fold(0) { m, v -> m or (1 shl (v - 1)) }

/**
 * Learnt clause deletion as soon as the learnt clauses outnumber the trail, with no glue clauses:
 * every learnt clause that is neither binary nor the reason of an assignment may be deleted.
 * Restarts and activities as in production, so deletion happens deep in the search.
 */
private val EAGER_DELETION = SatTuning(initialMaxLearnts = 1.0, glueLbd = 0)

/** [EAGER_DELETION] with Glucose restarts. */
private val EAGER_GLUCOSE = EAGER_DELETION.copy(restartPolicy = RestartPolicy.GLUCOSE)

/**
 * Learnt clause deletion before every decision (the limit is negative and only grows more so),
 * with no glue clauses, so that small formulas delete clauses and compact the arena all the time.
 */
private val CONSTANT_DELETION = SatTuning(initialMaxLearnts = -1e9, glueLbd = 0)

/** [CONSTANT_DELETION] with Glucose restarts. */
private val CONSTANT_GLUCOSE = CONSTANT_DELETION.copy(restartPolicy = RestartPolicy.GLUCOSE)

/** Collects the deletion statistics of several solvers, to check that a test exercises deletion. */
private class Exercised {
    var reductions = 0
    var compactions = 0
    var restarts = 0L

    fun add(solver: SatSolver) {
        reductions += solver.reductions
        compactions += solver.compactions
        restarts += solver.counters.restarts
    }
}

/**
 * Hidden clauses, added lazily as a [Theory]: at every fixpoint, those that are falsified or unit.
 * The models of the solver are then those of its own clauses and the hidden ones.
 */
private class LazyClauses(private val hidden: List<IntArray>) : Theory {
    override fun check(solver: SatSolver, total: Boolean): List<IntArray> = hidden.filter { c ->
        c.none { solver.isTrue(it) } && c.count { !solver.isFalse(it) } <= 1
    }
}

/**
 * Stress tests for the SAT core's data structures and learnt clause management: binary clauses
 * (separate watch lists), deletion of learnt clauses that are not glue clauses and compaction of
 * the clause arena, clauses added by a theory during search, and Glucose restarts.
 */
@OptIn(ExperimentalKotest::class)
internal class SatSolverStressSpec : FunSpec({

    val tunings = listOf(
        "default" to SatTuning.DEFAULT,
        "eager deletion" to EAGER_DELETION,
        "eager deletion, Glucose" to EAGER_GLUCOSE,
        "constant deletion" to CONSTANT_DELETION,
        "constant deletion, Glucose" to CONSTANT_GLUCOSE,
        "no glue" to NO_GLUE,
        "no glue, Glucose" to NO_GLUE_GLUCOSE,
    )

    test("binary-heavy formulas: a model exactly when brute force finds one") {
        for ((name, tuning) in tunings) {
            checkAll(fuzz(500, 71), binaryHeavy(2..12)) { f ->
                val solver = SatSolver(tuning)
                val sat = solver.load(f) && solver.solve()
                withClue("$name: $f") {
                    sat shouldBe f.models().isNotEmpty()
                    if (sat) f.satisfiedBy(solver.model(f.vars)) shouldBe true
                }
            }
        }
    }

    test("binary-heavy formulas: enumeration yields every model exactly once") {
        for ((name, tuning) in tunings) {
            checkAll(fuzz(200, 72), binaryHeavy(2..9)) { f ->
                val solver = SatSolver(tuning)
                val found = ArrayList<Int>()
                if (solver.load(f)) {
                    while (solver.solve()) {
                        found += solver.model(f.vars)
                        if (!solver.blockDecisions()) break
                    }
                }
                withClue("$name: $f") {
                    found.size shouldBe found.toSet().size
                    found.toSet() shouldBe f.models()
                }
            }
        }
    }

    test("binary-heavy formulas under assumptions: a model satisfies them, or the failed ones admit no model") {
        val assumptions = Arb.list(Arb.list(literal(10), 0..5), 1..4)
        for ((name, tuning) in tunings) {
            checkAll(fuzz(300, 73), binaryHeavy(4..10), assumptions) { f, calls ->
                val solver = SatSolver(tuning)
                solver.load(f)
                val models = f.models()
                for (call in calls) {
                    val valid = call.filter { abs(it) <= f.vars }
                    val sat = solver.solve(valid.map(::solverLit).toIntArray())
                    withClue("$name: $f under $valid") {
                        sat shouldBe models.any { m -> valid.all { holds(m, it) } }
                        if (sat) {
                            val model = solver.model(f.vars)
                            f.satisfiedBy(model) shouldBe true
                            valid.all { holds(model, it) } shouldBe true
                        } else {
                            val failed = solver.failedAssumptions.map(::dimacs)
                            valid.containsAll(failed) shouldBe true
                            models.none { m -> failed.all { holds(m, it) } } shouldBe true
                        }
                    }
                }
            }
        }
    }

    test("deleting every learnt clause that is not binary or locked keeps the solver correct, also when enumerating") {
        val exercised = Exercised()
        for ((name, tuning) in tunings.drop(1)) {
            checkAll(fuzz(150, 74), random3Sat(10..13)) { f ->
                val solver = SatSolver(tuning)
                val found = ArrayList<Int>()
                if (solver.load(f)) {
                    while (solver.solve()) {
                        found += solver.model(f.vars)
                        if (!solver.blockDecisions()) break
                    }
                }
                exercised.add(solver)
                withClue("$name: $f") {
                    found.size shouldBe found.toSet().size
                    found.toSet() shouldBe f.models()
                }
            }
        }
        exercised.reductions shouldBeGreaterThan 1000
    }

    test("larger random 3-SAT near the threshold agrees with a DPLL reference") {
        val exercised = Exercised()
        for ((name, tuning) in tunings) {
            checkAll(fuzz(40, 75), random3Sat(40..60)) { f ->
                val solver = SatSolver(tuning)
                val sat = solver.load(f) && solver.solve()
                if (tuning != SatTuning.DEFAULT) exercised.add(solver)
                withClue("$name: $f") {
                    sat shouldBe dpll(f)
                    if (sat) f.satisfiedBy(solver::modelValue) shouldBe true
                }
            }
        }
        exercised.reductions shouldBeGreaterThan 1000
        exercised.compactions shouldBeGreaterThan 20
        exercised.restarts shouldBeGreaterThan 100L
    }

    test("Glucose restarts happen on larger formulas, and the solver stays correct") {
        // Too large for the DPLL reference: unsatisfiability is checked against the solver with the default settings.
        var restarts = 0L
        for (tuning in listOf(SatTuning(restartPolicy = RestartPolicy.GLUCOSE), EAGER_GLUCOSE)) {
            checkAll(fuzz(10, 76), random3Sat(150..170)) { f ->
                val counters = SolverCounters()
                val solver = SatSolver(tuning, counters)
                val sat = solver.load(f) && solver.solve()
                restarts += counters.restarts
                withClue(f) {
                    if (sat) f.satisfiedBy(solver::modelValue) shouldBe true else SatSolver().let { it.load(f) && it.solve() } shouldBe false
                }
            }
        }
        restarts shouldBeGreaterThan 10L
    }

    test("clauses added by a theory during search, then deleted and added again, keep the solver correct") {
        val exercised = Exercised()
        for ((name, tuning) in tunings) {
            checkAll(fuzz(150, 77), random3Sat(9..12), Arb.int(0..100)) { f, share ->
                // Some of the clauses are known to the solver from the start, the others only to the theory.
                val split = f.clauses.size * share / 100
                val solver = SatSolver(tuning)
                solver.theory = LazyClauses(f.clauses.drop(split).map { c -> c.map(::solverLit).toIntArray() })
                val found = ArrayList<Int>()
                if (solver.load(Formula(f.vars, f.clauses.take(split)))) {
                    while (solver.solve()) {
                        found += solver.model(f.vars)
                        if (!solver.blockDecisions()) break
                    }
                }
                if (tuning != SatTuning.DEFAULT) exercised.add(solver)
                withClue("$name: $f, the first $split clauses given") {
                    found.size shouldBe found.toSet().size
                    found.toSet() shouldBe f.models()
                }
            }
        }
        exercised.reductions shouldBeGreaterThan 1000
        exercised.compactions shouldBeGreaterThan 100
    }

    test("a theory that is asked once the assumptions are placed gives the same verdicts, with fewer checks") {
        val assumptions = Arb.list(Arb.list(literal(12), 0..8), 1..4)
        for ((name, tuning) in tunings) {
            checkAll(fuzz(150, 79), random3Sat(9..12), Arb.int(0..100), assumptions) { f, share, calls ->
                val split = f.clauses.size * share / 100
                val solver = SatSolver(tuning)
                solver.assumeFirst = true
                solver.theory = LazyClauses(f.clauses.drop(split).map { c -> c.map(::solverLit).toIntArray() })
                val loaded = solver.load(Formula(f.vars, f.clauses.take(split)))
                val models = f.models()
                for (call in calls) {
                    val valid = call.filter { abs(it) <= f.vars }
                    val sat = loaded && solver.solve(valid.map(::solverLit).toIntArray())
                    withClue("$name: $f, the first $split clauses given, under $valid") {
                        sat shouldBe models.any { m -> valid.all { holds(m, it) } }
                        if (sat) f.satisfiedBy(solver.model(f.vars)) shouldBe true
                    }
                }
            }
        }

        var checks = 0
        val solver = SatSolver()
        solver.assumeFirst = true
        solver.theory = Theory { _, _ -> checks++; emptyList() }
        val assumed = IntArray(1000) { posLit(solver.newVar()) }
        repeat(5) { solver.newVar() }
        solver.solve(assumed) shouldBe true
        checks shouldBeLessThan 20
    }
})
