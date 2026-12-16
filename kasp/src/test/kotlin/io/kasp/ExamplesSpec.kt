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
    class Facts(val atoms: Set<Pair<String, List<String>>>) {
        /** The arguments of [predicate]'s atoms, as written. */
        fun raw(predicate: String): Set<List<String>> = atoms.filter { it.first == predicate }.map { it.second }.toSet()
        fun of(predicate: String): Set<List<Int>> = raw(predicate).map { args -> args.map { it.toInt() } }.toSet()
        fun ints(predicate: String): Set<Int> = of(predicate).map { it.single() }.toSet()
    }

    val atomPattern = Regex("""(\w+)\(([^)]*)\)""")

    fun parse(answer: String): Facts =
        Facts(atomPattern.findAll(answer).map { m -> m.groupValues[1] to m.groupValues[2].split(',').map { it.trim() } }.toSet())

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

    fun <T> permutations(items: List<T>): List<List<T>> =
        if (items.isEmpty()) listOf(emptyList()) else items.flatMap { x -> permutations(items - x).map { listOf(x) + it } }

    /** All ways to give each of [count] positions one of [values]. */
    fun <T> assignments(count: Int, values: List<T>): List<List<T>> =
        (1..count).fold(listOf(emptyList<T>())) { rows, _ -> rows.flatMap { row -> values.map { row + it } } }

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

    test("bin packing: the assignments that use the fewest bins") {
        val text = resource("bin_packing.instance.lp")
        val sizes = facts(text, "item").associate { (id, size) -> id to size }
        val capacity = facts(text, "capacity").single().single()
        val bins = (1..facts(text, "bins").single().single()).toList()
        val ids = sizes.keys.toList()
        val feasible = assignments(ids.size, bins).filter { a ->
            bins.all { b -> ids.indices.filter { a[it] == b }.sumOf { sizes.getValue(ids[it]) } <= capacity }
        }
        val fewest = feasible.minOf { it.toSet().size }
        val expected = feasible.filter { it.toSet().size == fewest }.map { a -> ids.indices.map { listOf(ids[it], a[it]) }.toSet() }.toSet()
        val actual = solve("bin_packing").map { it.of("in") }.toSet()
        actual.shouldNotBeEmpty()
        actual shouldBe expected
    }

    test("equal sum partition: every split into two halves with the same sum") {
        val values = facts(resource("equal_sum_partition.instance.lp"), "item").associate { (id, v) -> id to v }
        val expected = subsets(values.keys.toList()).filter { s -> 2 * s.sumOf { values.getValue(it) } == values.values.sum() }.toSet()
        expected.shouldNotBeEmpty()
        val actual = solve("equal_sum_partition")
        actual.size shouldBe expected.size
        actual.map { it.ints("left") }.toSet() shouldBe expected
    }

    test("family: ancestors, grandparents, siblings and cousins") {
        val text = resource("family.instance.lp")
        val parent = facts(text, "parent").map { it[0] to it[1] }.toSet()
        val male = facts(text, "male").map { it.single() }.toSet()
        val female = facts(text, "female").map { it.single() }.toSet()
        val ancestor = generateSequence(parent) { known -> known + known.flatMap { (a, b) -> known.filter { it.first == b }.map { a to it.second } } }
            .zipWithNext().first { (before, after) -> before == after }.first
        val grandparent = parent.flatMap { (a, b) -> parent.filter { it.first == b }.map { a to it.second } }.toSet()
        val sibling = parent.flatMap { (p, x) -> parent.filter { it.first == p && it.second != x }.map { x to it.second } }.toSet()
        val cousin = parent.flatMap { (p, x) -> parent.flatMap { (q, y) -> if (p to q in sibling) listOf(x to y) else emptyList() } }.toSet()
        fun pairs(set: Set<Pair<Int, Int>>) = set.map { listOf(it.first, it.second) }.toSet()
        val answer = solve("family").single()
        answer.of("ancestor") shouldBe pairs(ancestor)
        answer.of("grandparent") shouldBe pairs(grandparent)
        answer.of("grandfather") shouldBe pairs(grandparent.filter { it.first in male }.toSet())
        answer.of("grandmother") shouldBe pairs(grandparent.filter { it.first in female }.toSet())
        answer.of("sibling") shouldBe pairs(sibling)
        answer.of("cousin") shouldBe pairs(cousin)
        pairs(cousin).shouldNotBeEmpty()
    }

    context("graph coloring") {
        val text = resource("graph_coloring.instance.lp")
        val nodes = facts(text, "node").map { it.single() }
        val edges = facts(text, "edge").map { it[0] to it[1] }
        fun proper(colors: Int) =
            assignments(nodes.size, (1..colors).toList()).filter { a -> edges.all { (x, y) -> a[x - 1] != a[y - 1] } }
        fun paint(a: List<Int>) = nodes.map { listOf(it, a[it - 1]) }.toSet()

        test("every proper coloring with three colors") {
            val expected = proper(3).map(::paint).toSet()
            expected.shouldNotBeEmpty()
            val actual = solve("graph_coloring", instance = text)
            actual.size shouldBe expected.size
            actual.map { it.of("paint") }.toSet() shouldBe expected
        }

        test("chromatic number: the colorings that use the fewest of four colors") {
            val colorings = proper(4)
            val fewest = colorings.minOf { it.toSet().size }
            fewest shouldBe 3
            val expected = colorings.filter { it.toSet().size == fewest }.map(::paint).toSet()
            solve("chromatic_number", instance = text).map { it.of("paint") }.toSet() shouldBe expected
        }
    }

    test("n queens: every placement, for boards of 4 to 8") {
        for (n in 4..8) {
            val columns = (1..n).toList()
            val expected = permutations(columns).filter { p ->
                p.indices.all { i -> (i + 1 until n).all { j -> kotlin.math.abs(p[i] - p[j]) != j - i } }
            }.map { p -> p.mapIndexed { row, column -> listOf(row + 1, column) }.toSet() }.toSet()
            val actual = solve("n_queens", instance = "", constants = mapOf("n" to n.toLong())).map { it.of("queen") }
            actual.size shouldBe expected.size
            actual.toSet() shouldBe expected
        }
    }

    test("numerical 3-dimensional matching: every way to form triples with the target sum") {
        val text = resource("numerical_3d_matching.instance.lp")
        fun values(name: String) = facts(text, name).sortedBy { it[0] }.map { it[1] }
        val (x, y, z) = listOf(values("x"), values("y"), values("z"))
        val target = facts(text, "target").single().single()
        val indices = x.indices.map { it + 1 }
        val expected = permutations(indices).flatMap { py ->
            permutations(indices).filter { pz -> indices.all { i -> x[i - 1] + y[py[i - 1] - 1] + z[pz[i - 1] - 1] == target } }
                .map { pz -> indices.map { i -> listOf(i, py[i - 1], pz[i - 1]) }.toSet() }
        }.toSet()
        expected.shouldNotBeEmpty()
        val actual = solve("numerical_3d_matching")
        actual.size shouldBe expected.size
        actual.map { it.of("pick") }.toSet() shouldBe expected
    }

    test("perfect numbers up to 500") {
        val expected = (1..500).filter { n -> (1 until n).filter { n % it == 0 }.sum() == n }.toSet()
        expected shouldBe setOf(6, 28, 496)
        solve("perfect_numbers", instance = "").single().ints("perfect") shouldBe expected
    }

    test("primes up to 30 and 100") {
        for (n in listOf(30, 100)) {
            val expected = (2..n).filter { p -> (2 until p).none { p % it == 0 } }.toSet()
            solve("primes", instance = "", constants = mapOf("n" to n.toLong())).single().ints("prime") shouldBe expected
        }
    }

    test("ramsey: graphs without a triangle or three unconnected nodes exist on 5 nodes and not on 6") {
        fun graphs(n: Int): Set<Set<List<Int>>> {
            val pairs = (1..n).flatMap { a -> (a + 1..n).map { b -> listOf(a, b) } }
            return subsets(pairs).filter { edges ->
                (1..n).all { a -> (a + 1..n).all { b -> (b + 1..n).all { c ->
                    val present = listOf(listOf(a, b), listOf(b, c), listOf(a, c)).count { it in edges }
                    present != 0 && present != 3
                } } }
            }.toSet()
        }
        for (n in 5..6) {
            val expected = graphs(n)
            val actual = solve("ramsey", instance = "", constants = mapOf("n" to n.toLong()))
            actual.size shouldBe expected.size
            actual.map { it.of("edge") }.toSet() shouldBe expected
        }
        graphs(5).size shouldBe 12
        graphs(6) shouldBe emptySet()
    }

    test("wolf, goat and cabbage: every plan with exactly t crossings") {
        // State: which bank (true = far bank) the farmer, wolf, goat and cabbage are on.
        val things = listOf("wolf", "goat", "cabbage")
        fun safe(state: List<Boolean>) = !(state[1] == state[2] && state[0] != state[1]) && !(state[2] == state[3] && state[0] != state[2])
        fun plans(steps: Int): Set<Set<Pair<String, Int>>> {
            fun walk(state: List<Boolean>, time: Int): List<List<Pair<String, Int>>> =
                if (time == steps) (if (state.all { it }) listOf(emptyList()) else emptyList())
                else (listOf<String?>(null) + things).flatMap { passenger ->
                    val index = passenger?.let { things.indexOf(it) + 1 }
                    if (index != null && state[index] != state[0]) emptyList()
                    else {
                        val next = state.mapIndexed { i, side -> if (i == 0 || i == index) !side else side }
                        if (!safe(next)) emptyList()
                        else walk(next, time + 1).map { rest -> (if (passenger != null) listOf(passenger to time) else emptyList()) + rest }
                    }
                }
            return walk(listOf(false, false, false, false), 0).map { it.toSet() }.toSet()
        }
        for (t in listOf(5, 6, 7, 9)) {
            val expected = plans(t)
            val actual = solve("wolf_goat_cabbage", instance = "", constants = mapOf("t" to t.toLong()))
                .map { a -> a.raw("carry").map { (thing, time) -> thing to time.toInt() }.toSet() }
            actual.size shouldBe expected.size
            actual.toSet() shouldBe expected
        }
        plans(7).size shouldBe 2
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
