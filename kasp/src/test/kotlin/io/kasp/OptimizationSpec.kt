package io.kasp

import io.kasp.solve.SatSolver
import io.kasp.solve.negLit
import io.kasp.solve.posLit
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldContainExactly

import io.kotest.matchers.collections.shouldBeIn
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe

/** Optimal answer sets with both optimization strategies, on programs with known optima. */
internal class OptimizationSpec : FunSpec({

    /** Optimal answer sets with their full cost lists (zero costs included). */
    fun solve(program: String, strategy: OptimizationStrategy, models: Int = 0): Map<String, List<Cost>> =
        kasp { Kasp.solve(program, SolveOptions(models = models, optimizationStrategy = strategy)) }
            .associate { it.toString() to it.cost }

    for (strategy in OptimizationStrategy.entries) {
        context("$strategy") {
            test("no answer sets") {
                solve("a :- not a. :~ a. [1@1]", strategy) shouldBe emptyMap()
                solve("{a}. :- a. :- not a. :~ a. [1@1]", strategy) shouldBe emptyMap()
                solve("{a; b}. :- a. :- b. :- not a, not b. :~ a. [1@1] :~ b. [1@2]", strategy) shouldBe emptyMap()
            }

            test("zero cost") {
                solve("{a; b}. :~ a. [1@1] :~ b. [1@1]", strategy) shouldBe mapOf("" to listOf(Cost(1, 0)))
            }

            test("ties: every optimal answer set") {
                val program = "1 {a; b; c} 1. :~ a. [2@1, a] :~ b. [2@1, b] :~ c. [3@1, c]"
                solve(program, strategy) shouldBe mapOf("a" to listOf(Cost(1, 2)), "b" to listOf(Cost(1, 2)))
                solve(program, strategy, models = 1).keys.single() shouldBeIn setOf("a", "b")
                solve(program, strategy, models = 2).keys shouldBe setOf("a", "b")
            }

            test("levels: higher levels first, lower levels break ties") {
                val program = "1 {x; y; z} 1. :~ x. [1@3] :~ y. [2@1] :~ z. [1@1]"
                solve(program, strategy) shouldBe mapOf("z" to listOf(Cost(3, 0), Cost(1, 1)))
                solve("1 {x; y} 1. :~ x. [1@2] :~ y. [5@1]", strategy) shouldBe mapOf("y" to listOf(Cost(2, 0), Cost(1, 5)))
            }

            test("violations with the same tuple are counted once") {
                val program = "{b; c}. :- not b, not c. :~ b. [2@1] :~ c. [2@1]"
                solve(program, strategy) shouldBe mapOf("b" to listOf(Cost(1, 2)), "c" to listOf(Cost(1, 2)), "b c" to listOf(Cost(1, 2)))
                // Same weight and level but different terms: two tuples.
                solve("{b; c}. :- not b, not c. :~ b. [2@1, b] :~ c. [2@1, c]", strategy).keys shouldBe setOf("b", "c")
            }

            test("negative weights and #maximize") {
                solve("{a; b}. :~ a. [-2@1] :~ b. [1@1]", strategy) shouldBe mapOf("a" to listOf(Cost(1, -2)))
                solve("{p(1..3)}. :- p(1), p(3). #maximize{X : p(X)}. #show p/1.", strategy).keys shouldBe setOf("p(2) p(3)")
            }

            test("weights with overlapping cores: a minimum weight vertex cover") {
                val program = """
                    node(1..4). edge(1,2). edge(2,3). edge(3,4). edge(4,1). edge(1,3).
                    w(1,3). w(2,2). w(3,3). w(4,2).
                    { in(X) } :- node(X).
                    :- edge(X,Y), not in(X), not in(Y).
                    :~ in(X), w(X,W). [W@1, X]
                    #show in/1.
                """
                solve(program, strategy) shouldBe mapOf("in(1) in(3)" to listOf(Cost(1, 6)))
            }

            test("at least 3 of 5: cores whose relaxation must be relaxed again") {
                val program = "{a; b; c; d; e}. :- #count{a : a; b : b; c : c; d : d; e : e} < 3. :~ a. [1@1, a] :~ b. [1@1, b] :~ c. [1@1, c] :~ d. [1@1, d] :~ e. [1@1, e]"
                val optimal = solve(program, strategy)
                optimal.keys.map { it.split(" ").size }.toSet() shouldBe setOf(3)
                optimal.size shouldBe 10
                optimal.values.toSet() shouldBe setOf(listOf(Cost(1, 3)))
                val weighted = "{a; b; c; d; e}. :- #count{a : a; b : b; c : c; d : d; e : e} < 3. :~ a. [5@1, a] :~ b. [4@1, b] :~ c. [3@1, c] :~ d. [2@1, d] :~ e. [1@1, e]"
                solve(weighted, strategy) shouldBe mapOf("c d e" to listOf(Cost(1, 6)))
            }

            test("disjunction with head cycles (not head-cycle-free)") {
                val program = "{c}. a | b :- c. a :- b. b :- a. :~ a. [1@1] :~ not c. [3@1]"
                solve(program, strategy) shouldBe mapOf("a b c" to listOf(Cost(1, 1)))
                val levels = "p | q. p :- q. q :- p. r | s :- p. :~ r. [1@2] :~ s. [1@1]"
                solve(levels, strategy) shouldBe mapOf("p q s" to listOf(Cost(2, 0), Cost(1, 1)))
            }
        }
    }

    test("improving answer sets always come from branch and bound") {
        val program = "1 {a; b; c} 1. :~ a. [3] :~ b. [1] :~ c. [2]"
        val options = SolveOptions(optimization = Optimization.IMPROVING, optimizationStrategy = OptimizationStrategy.CORE_GUIDED)
        val seen = kasp { Kasp.solve(program, options) }.toList()
        seen.last().toString() shouldBe "b"
        seen.zipWithNext().forEach { (a, b) -> (b.cost.single().value < a.cost.single().value) shouldBe true }
    }

    test("ignoring weak constraints does not depend on the strategy") {
        val options = SolveOptions(optimization = Optimization.IGNORE, optimizationStrategy = OptimizationStrategy.CORE_GUIDED)
        kasp { Kasp.solve("{a; b}. :~ a. [1@1]", options) }.toList() shouldHaveSize 4
    }

    test("the failed assumptions are those that cannot hold together") {
        val solver = SatSolver()
        val (a, b, c, d) = List(4) { solver.newVar() }
        solver.addClause(intArrayOf(negLit(a), negLit(b)))
        solver.addClause(intArrayOf(negLit(c), posLit(d)))
        solver.solve(intArrayOf(posLit(c), posLit(a), posLit(b))) shouldBe false
        solver.failedAssumptions.toSet() shouldBe setOf(posLit(a), posLit(b))
        solver.solve(intArrayOf(posLit(c), posLit(a), negLit(d))) shouldBe false
        solver.failedAssumptions.toSet() shouldBe setOf(posLit(c), negLit(d))
        solver.solve(intArrayOf(posLit(c), posLit(a))) shouldBe true
        solver.modelValue(d) shouldBe true
        // Assumptions never become clauses: without them, b may be true again.
        solver.solve(intArrayOf(posLit(b))) shouldBe true
        solver.solve() shouldBe true
        solver.ok shouldBe true
    }

    test("an assumption that is false at the root fails alone") {
        val solver = SatSolver()
        val a = solver.newVar()
        val b = solver.newVar()
        solver.addClause(intArrayOf(negLit(a)))
        solver.solve(intArrayOf(posLit(b), posLit(a))) shouldBe false
        solver.failedAssumptions.toList() shouldContainExactly listOf(posLit(a))
    }
})
