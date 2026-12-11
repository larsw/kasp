package io.kasp

import io.kasp.solve.SatSolver
import io.kasp.solve.SatTuning
import io.kasp.solve.negLit
import io.kasp.solve.posLit
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.flatMap
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.map
import io.kotest.property.checkAll

/** A CNF over variables `1..vars`; literals are DIMACS-style (negative = negated). */
private data class Cnf(val vars: Int, val clauses: List<List<Int>>) {
    fun satisfiedBy(model: Set<Int>): Boolean = clauses.all { c -> c.any { l -> (l > 0) == (Math.abs(l) in model) } }

    /** All models, by brute force, as sets of true variables. */
    fun models(): Set<Set<Int>> = (0 until (1 shl vars)).map { mask ->
        (1..vars).filter { mask and (1 shl (it - 1)) != 0 }.toSet()
    }.filter(::satisfiedBy).toSet()

    override fun toString(): String = clauses.joinToString(" ∧ ") { c -> c.joinToString(" ∨ ", "(", ")") }
}

private fun cnfs(maxVars: Int): Arb<Cnf> = Arb.int(1..maxVars).flatMap { vars ->
    val literal = Arb.bind(Arb.int(1..vars), Arb.boolean()) { v, neg -> if (neg) -v else v }
    // Around 4.3 clauses per variable is where random 3-SAT is hardest; mix clause lengths around it.
    Arb.list(Arb.list(literal, 1..4), 0..vars * 5).map { Cnf(vars, it) }
}

/** Random 3-SAT near the hardness peak (about 4.3 clauses per variable), so that the search has conflicts. */
private fun hard3Sat(vars: IntRange): Arb<Cnf> = Arb.int(vars).flatMap { n ->
    val literal = Arb.bind(Arb.int(1..n), Arb.boolean()) { v, neg -> if (neg) -v else v }
    Arb.list(Arb.list(literal, 3..3), n * 4..n * 5).map { Cnf(n, it) }
}

private fun SatSolver.load(cnf: Cnf): Boolean {
    repeat(cnf.vars) { newVar() }
    return cnf.clauses.all { c -> addClause(c.map { if (it > 0) posLit(it) else negLit(-it) }.toIntArray()) }
}

private fun SatSolver.model(vars: Int): Set<Int> = (1..vars).filter(::modelValue).toSet()

private fun dimacs(lit: Int): Int = if (lit and 1 == 0) lit shr 1 else -(lit shr 1)

private fun solverLit(l: Int): Int = if (l > 0) posLit(l) else negLit(-l)

/** Random assumptions over `1..vars` (DIMACS-style), possibly repeated or complementary. */
private fun assumptionLists(maxVars: Int): Arb<List<Int>> =
    Arb.list(Arb.bind(Arb.int(1..maxVars), Arb.boolean()) { v, neg -> if (neg) -v else v }, 0..5)

/** Checks one call of solve under [assumptions] against brute force, as described in the spec. */
private fun SatSolver.checkAssumptions(cnf: Cnf, assumptions: List<Int>) {
    val valid = assumptions.filter { Math.abs(it) <= cnf.vars }
    val sat = solve(valid.map(::solverLit).toIntArray())
    fun satisfies(m: Set<Int>, lits: List<Int>) = lits.all { (it > 0) == (Math.abs(it) in m) }
    withClue("assumptions $valid") {
        sat shouldBe cnf.models().any { satisfies(it, valid) }
        if (sat) {
            cnf.satisfiedBy(model(cnf.vars)) shouldBe true
            satisfies(model(cnf.vars), valid) shouldBe true
        } else {
            // The failed assumptions are assumptions, and no model satisfies them all.
            val failed = failedAssumptions.map(::dimacs)
            valid.containsAll(failed) shouldBe true
            cnf.models().none { satisfies(it, failed) } shouldBe true
        }
    }
}

@OptIn(ExperimentalKotest::class)
internal class SatSolverPropertySpec : FunSpec({

    test("the solver finds a model exactly when one exists, and its models are models") {
        checkAll(2000, cnfs(maxVars = 9)) { cnf ->
            val solver = SatSolver()
            val sat = solver.load(cnf) && solver.solve()
            withClue(cnf) {
                sat shouldBe cnf.models().isNotEmpty()
                if (sat) cnf.satisfiedBy(solver.model(cnf.vars)) shouldBe true
            }
        }
    }

    test("enumeration with blockDecisions yields every model exactly once") {
        // Up to 2^7 models per formula, each found by its own solve() call.
        checkAll(300, cnfs(maxVars = 7)) { cnf ->
            val solver = SatSolver()
            val found = ArrayList<Set<Int>>()
            if (solver.load(cnf)) {
                while (solver.solve()) {
                    found += solver.model(cnf.vars)
                    if (!solver.blockDecisions()) break
                }
            }
            withClue(cnf) {
                found.size shouldBe found.toSet().size
                found.toSet() shouldBe cnf.models()
            }
        }
    }
    test("restarts at every conflict, eager clause deletion and activity rescaling keep the solver correct") {
        checkAll(PropTestConfig(iterations = 300, seed = 41), hard3Sat(10..14)) { cnf ->
            val solver = SatSolver(AGGRESSIVE)
            val sat = solver.load(cnf) && solver.solve()
            withClue(cnf) {
                sat shouldBe cnf.models().isNotEmpty()
                if (sat) cnf.satisfiedBy(solver.model(cnf.vars)) shouldBe true
            }
        }
    }

    test("enumeration stays complete and duplicate-free with the aggressive settings") {
        checkAll(PropTestConfig(iterations = 150, seed = 42), hard3Sat(6..9)) { cnf ->
            val solver = SatSolver(AGGRESSIVE)
            val found = ArrayList<Set<Int>>()
            if (solver.load(cnf)) {
                while (solver.solve()) {
                    found += solver.model(cnf.vars)
                    if (!solver.blockDecisions()) break
                }
            }
            withClue(cnf) {
                found.size shouldBe found.toSet().size
                found.toSet() shouldBe cnf.models()
            }
        }
    }

    test("solving under assumptions: a model satisfies them, or the failed ones admit no model") {
        // Several calls on one solver: learnt clauses must stay valid under different assumptions.
        checkAll(PropTestConfig(iterations = 1000, seed = 43), cnfs(maxVars = 8), Arb.list(assumptionLists(8), 1..4)) { cnf, calls ->
            val solver = SatSolver()
            val loaded = solver.load(cnf)
            withClue(cnf) {
                for (assumptions in calls) solver.checkAssumptions(cnf, assumptions)
                (loaded && solver.solve()) shouldBe cnf.models().isNotEmpty()
            }
        }
    }

    test("solving under assumptions stays correct with the aggressive settings") {
        checkAll(PropTestConfig(iterations = 300, seed = 44), hard3Sat(8..12), Arb.list(assumptionLists(12), 1..4)) { cnf, calls ->
            val solver = SatSolver(AGGRESSIVE)
            solver.load(cnf)
            withClue(cnf) { for (assumptions in calls) solver.checkAssumptions(cnf, assumptions) }
        }
    }

    test("enumeration under assumptions yields every model that satisfies them exactly once") {
        checkAll(PropTestConfig(iterations = 300, seed = 45), cnfs(maxVars = 7), assumptionLists(7)) { cnf, assumptions ->
            val valid = assumptions.filter { Math.abs(it) <= cnf.vars }
            val solver = SatSolver()
            val found = ArrayList<Set<Int>>()
            if (solver.load(cnf)) {
                val lits = valid.map(::solverLit).toIntArray()
                while (solver.solve(lits)) {
                    found += solver.model(cnf.vars)
                    if (!solver.blockDecisions()) break
                }
            }
            withClue("$cnf under $valid") {
                found.size shouldBe found.toSet().size
                found.toSet() shouldBe cnf.models().filter { m -> valid.all { (it > 0) == (Math.abs(it) in m) } }.toSet()
            }
        }
    }

    test("the default settings are the production ones") {
        SatTuning.DEFAULT shouldBe SatTuning(restartBase = 100, initialMaxLearnts = 4000.0, varActivityLimit = 1e100, clauseActivityLimit = 1e20)
    }
})
