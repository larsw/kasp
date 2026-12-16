package io.kasp

import io.kasp.syntax.Term
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.shouldBe

/**
 * The classic problems in `examples/`, each run on its instance file and compared with a brute
 * force search over the same facts. The brute force code shares nothing with the encodings, so
 * an encoding that is wrong, or a solver that loses or invents answer sets, shows up as a
 * difference between the two sets of answers.
 */
internal class ExamplesSpec : FunSpec({

    /** A predicate's arguments in one answer set, for example `in(3)` gives `[3]`. */
    class Facts(val atoms: Set<Pair<String, List<Int>>>) {
        fun of(predicate: String): Set<List<Int>> = atoms.filter { it.first == predicate }.map { it.second }.toSet()
        fun ints(predicate: String): Set<Int> = of(predicate).map { it.single() }.toSet()
    }

    val atomPattern = Regex("""(\w+)\(([^)]*)\)""")

    fun parse(answer: String): Facts =
        Facts(atomPattern.findAll(answer).map { m -> m.groupValues[1] to m.groupValues[2].split(',').map { it.trim().toInt() } }.toSet())

    fun resource(name: String): String =
        checkNotNull(ExamplesSpec::class.java.getResource("/examples/$name")) { "missing example $name" }.readText()

    /** The integer facts `predicate(a, b, ...)` of [text], with intervals such as `node(1..6)` expanded. */
    fun facts(text: String, predicate: String): List<List<Int>> =
        Regex("""\b$predicate\(([^)]*)\)\.""").findAll(text).flatMap { m ->
            m.groupValues[1].split(',').map { arg ->
                val (from, to) = arg.trim().split("..").let { it.first().toInt() to it.last().toInt() }
                (from..to).toList()
            }.fold(listOf(emptyList<Int>())) { rows, values -> rows.flatMap { row -> values.map { row + it } } }
        }.toList()

    /** All answer sets of an example (encoding plus instance), parsed. Optimization finds the optimal ones. */
    fun solve(problem: String, instance: String = resource("$problem.instance.lp"), constants: Map<String, Long> = emptyMap()): List<Facts> {
        val options = SolveOptions(models = 0, constants = constants.mapValues { Term.Num(it.value) })
        return kasp { Kasp.solve(resource("$problem.lp") + "\n" + instance, options) }.map { parse(it.toString()) }.toList()
    }

    /** All subsets of [items]. */
    fun <T> subsets(items: List<T>): List<Set<T>> =
        (0 until (1 shl items.size)).map { mask -> items.filterIndexed { i, _ -> mask and (1 shl i) != 0 }.toSet() }

    /** The subsets that [valid] accepts and that score best by [score] (lowest, or highest when [maximize]). */
    fun <T> best(items: List<T>, maximize: Boolean, valid: (Set<T>) -> Boolean, score: (Set<T>) -> Int): Set<Set<T>> {
        val candidates = subsets(items).filter(valid)
        val optimum = (if (maximize) candidates.maxOf(score) else candidates.minOf(score))
        return candidates.filter { score(it) == optimum }.toSet()
    }

    context("graph problems") {
        fun graph(problem: String): Pair<List<Int>, Set<Set<Int>>> {
            val text = resource("$problem.instance.lp")
            return facts(text, "node").map { it.single() } to facts(text, "edge").map { it.toSet() }.toSet()
        }

        /** Problem name, whether it maximizes, and whether a node set is a solution (given nodes and edges). */
        class GraphProblem(val name: String, val maximize: Boolean, val valid: (List<Int>, Set<Set<Int>>, Set<Int>) -> Boolean)

        val problems = listOf(
            GraphProblem("clique", true) { _, edges, s -> s.all { a -> s.all { b -> a >= b || setOf(a, b) in edges } } },
            GraphProblem("independent_set", true) { _, edges, s -> edges.none { e -> e.all { it in s } } },
            GraphProblem("vertex_cover", false) { _, edges, s -> edges.all { e -> e.any { it in s } } },
            GraphProblem("dominating_set", false) { nodes, edges, s ->
                nodes.all { n -> n in s || edges.any { e -> n in e && (e - n).single() in s } }
            },
        )

        for (problem in problems) {
            test(problem.name) {
                val (nodes, edges) = graph(problem.name)
                val expected = best(nodes, problem.maximize, { problem.valid(nodes, edges, it) }) { it.size }
                val actual = solve(problem.name).map { it.ints("in") }.toSet()
                actual.shouldNotBeEmpty()
                actual shouldBe expected
            }
        }
    }

    test("knapsack: the most valuable selection that fits") {
        val text = resource("knapsack.instance.lp")
        val items = facts(text, "item").associate { (id, weight, value) -> id to (weight to value) }
        val capacity = facts(text, "capacity").single().single()
        val expected = best(items.keys.toList(), maximize = true,
            valid = { s -> s.sumOf { items.getValue(it).first } <= capacity }, score = { s -> s.sumOf { items.getValue(it).second } })
        val actual = solve("knapsack").map { it.ints("take") }.toSet()
        actual.shouldNotBeEmpty()
        actual shouldBe expected
    }

    test("subset sum: every subset with the target sum") {
        val text = resource("subset_sum.instance.lp")
        val numbers = facts(text, "number").map { it.single() }
        val target = facts(text, "target").single().single()
        val expected = subsets(numbers).filter { it.sum() == target }.toSet()
        val actual = solve("subset_sum")
        actual.size shouldBe expected.size
        actual.map { it.ints("pick") }.toSet() shouldBe expected
    }

    test("sat: every satisfying assignment") {
        val text = resource("sat.instance.lp")
        val vars = facts(text, "var").map { it.single() }
        val clauses = facts(text, "clause").map { it.single() }
        val pos = facts(text, "pos").map { it[0] to it[1] }
        val neg = facts(text, "neg").map { it[0] to it[1] }
        val expected = subsets(vars).filter { t ->
            clauses.all { c -> pos.any { it.first == c && it.second in t } || neg.any { it.first == c && it.second !in t } }
        }.toSet()
        val actual = solve("sat")
        actual.size shouldBe expected.size
        actual.map { it.ints("true") }.toSet() shouldBe expected
    }

    test("maxsat: the assignments that violate the fewest clauses") {
        val text = resource("maxsat.instance.lp")
        val vars = facts(text, "var").map { it.single() }
        val clauses = facts(text, "clause").map { it.single() }
        val pos = facts(text, "pos").map { it[0] to it[1] }
        val neg = facts(text, "neg").map { it[0] to it[1] }
        fun violated(t: Set<Int>) =
            clauses.count { c -> !(pos.any { it.first == c && it.second in t } || neg.any { it.first == c && it.second !in t }) }
        val expected = best(vars, maximize = false, valid = { true }, score = ::violated)
        (violated(expected.first()) > 0) shouldBe true // the instance is unsatisfiable, or the test says nothing
        val actual = solve("maxsat").map { it.ints("true") }.toSet()
        actual shouldBe expected
    }

    test("tsp: the shortest tours from city 1") {
        val text = resource("tsp.instance.lp")
        val cities = facts(text, "city").map { it.single() }
        val dist = facts(text, "dist").associate { (x, y, d) -> (x to y) to d }
        fun <T> permutations(items: List<T>): List<List<T>> =
            if (items.isEmpty()) listOf(emptyList()) else items.flatMap { x -> permutations(items - x).map { listOf(x) + it } }
        val tours = permutations(cities - 1).map { order -> (listOf(1) + order + 1).zipWithNext() }
        val optimum = tours.minOf { t -> t.sumOf { dist.getValue(it) } }
        val expected = tours.filter { t -> t.sumOf { dist.getValue(it) } == optimum }.map { it.map { (x, y) -> listOf(x, y) }.toSet() }.toSet()
        val actual = solve("tsp").map { it.of("tour") }.toSet()
        actual.shouldNotBeEmpty()
        actual shouldBe expected
    }

    test("max flow: the whole-number flows of maximum value") {
        val text = resource("max_flow.instance.lp")
        val arcs = facts(text, "arc")
        val source = facts(text, "source").single().single()
        val sink = facts(text, "sink").single().single()
        val nodes = arcs.flatMap { listOf(it[0], it[1]) }.toSet()
        val assignments = arcs.fold(listOf(emptyList<Int>())) { rows, arc -> rows.flatMap { row -> (0..arc[2]).map { row + it } } }
        val conserved = assignments.filter { f ->
            (nodes - source - sink).all { n ->
                arcs.indices.filter { arcs[it][1] == n }.sumOf { f[it] } == arcs.indices.filter { arcs[it][0] == n }.sumOf { f[it] }
            }
        }
        fun value(f: List<Int>) = arcs.indices.filter { arcs[it][1] == sink }.sumOf { f[it] }
        val optimum = conserved.maxOf(::value)
        val expected = conserved.filter { value(it) == optimum }
            .map { f -> arcs.indices.map { listOf(arcs[it][0], arcs[it][1], f[it]) }.toSet() }.toSet()
        optimum shouldBe 5
        solve("max_flow").map { it.of("flow") }.toSet() shouldBe expected
    }

    context("sudoku") {
        test("the 9 by 9 puzzle has one solution that keeps the clues and obeys the rules") {
            val solutions = solve("sudoku")
            solutions.size shouldBe 1
            val grid = solutions.single().of("value").associate { (r, c, v) -> (r to c) to v }
            grid.size shouldBe 81
            facts(resource("sudoku.instance.lp"), "given").all { (r, c, v) -> grid[r to c] == v } shouldBe true
            val units = (1..9).flatMap { i ->
                listOf(
                    (1..9).map { grid.getValue(i to it) },
                    (1..9).map { grid.getValue(it to i) },
                    (0..8).map { k -> grid.getValue((((i - 1) / 3) * 3 + k / 3 + 1) to (((i - 1) % 3) * 3 + k % 3 + 1)) },
                )
            }
            units.all { it.toSet() == (1..9).toSet() } shouldBe true
        }

        test("an empty 4 by 4 board has 288 fillings") {
            solve("sudoku", instance = "", constants = mapOf("b" to 2L)).size shouldBe 288
        }
    }
})
