package io.kasp

import io.kasp.solve.SatTuning
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.bind
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.orNull
import io.kotest.property.checkAll
import kotlin.random.Random

/**
 * Cross-checks the solver against a brute-force implementation of the answer set semantics
 * (Gelfond-Lifschitz reduct and minimal models) on random small ground programs.
 */
@OptIn(ExperimentalKotest::class)
internal class OracleSpec : FunSpec({

    test("random normal programs agree with the oracle") {
        checkAll(PropTestConfig(iterations = 400, seed = 1234), programs(disjunction = false, choice = false, aggregates = false)) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("random disjunctive programs agree with the oracle") {
        checkAll(PropTestConfig(iterations = 400, seed = 99), programs(disjunction = true, choice = false, aggregates = false)) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("random programs with choices, constraints and #count agree with the oracle") {
        checkAll(PropTestConfig(iterations = 400, seed = 7), programs(disjunction = true, choice = true, aggregates = true)) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("the oracle agrees when the solver restarts constantly and deletes learnt clauses eagerly") {
        // Restarts, clause deletion and activity rescaling never happen on these small programs with
        // the production settings; AGGRESSIVE makes them happen all the time.
        val kinds = listOf(
            21L to programs(disjunction = false, choice = false, aggregates = false),
            22L to programs(disjunction = true, choice = false, aggregates = false),
            23L to programs(disjunction = true, choice = true, aggregates = true),
        )
        for ((seed, kind) in kinds) {
            checkAll(PropTestConfig(iterations = 300, seed = seed), kind) { p ->
                withClue(p.text) { tunedAnswers(p.text, AGGRESSIVE) shouldBe p.oracle() }
            }
        }
    }

    test("the oracle agrees when no learnt clause is a glue clause, with Luby and with Glucose restarts") {
        // NO_GLUE lets learnt clause deletion remove clauses of any LBD, loop nogoods included.
        val kinds = listOf(
            24L to programs(disjunction = false, choice = false, aggregates = false),
            25L to programs(disjunction = true, choice = true, aggregates = true),
        )
        for ((seed, kind) in kinds) {
            for (tuning in listOf(NO_GLUE, NO_GLUE_GLUCOSE)) {
                checkAll(PropTestConfig(iterations = 200, seed = seed), kind) { p ->
                    withClue("${tuning.restartPolicy}\n${p.text}") { tunedAnswers(p.text, tuning) shouldBe p.oracle() }
                }
            }
        }
    }

    test("both optimization strategies agree with the oracle when no learnt clause is a glue clause") {
        checkAll(PropTestConfig(iterations = 200, seed = 56), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
            val weak = ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            val expected = p.optimal(weak)
            withClue(text) {
                for (strategy in OptimizationStrategy.entries) {
                    withClue(strategy) { optimalAnswers(text, strategy, models = 0, NO_GLUE).toMap() shouldBe expected }
                }
            }
        }
    }

    test("random programs with weak constraints: both optimization strategies find the oracle's optimal answer sets and costs") {
        // Several levels, negative and zero weights, and tuples shared by several weak constraints.
        val kinds = listOf(
            51L to programs(disjunction = false, choice = false, aggregates = false),
            52L to programs(disjunction = true, choice = false, aggregates = false),
            53L to programs(disjunction = true, choice = true, aggregates = true),
        )
        for ((seed, kind) in kinds) {
            checkAll(PropTestConfig(iterations = 300, seed = seed), kind, weakConstraints(6)) { p, ws ->
                val weak = ws.map { it.over(p.atoms) }
                val text = p.text + "\n" + weak.joinToString("\n")
                val expected = p.optimal(weak)
                withClue(text) {
                    for (strategy in OptimizationStrategy.entries) {
                        withClue(strategy) {
                            val all = optimalAnswers(text, strategy, models = 0)
                            all.size shouldBe all.toSet().size
                            all.toMap() shouldBe expected
                            val first = optimalAnswers(text, strategy, models = 1)
                            first.size shouldBe minOf(1, expected.size)
                            first.forEach { (answer, cost) -> expected[answer] shouldBe cost }
                        }
                    }
                }
            }
        }
    }

    test("core-guided optimization agrees with the oracle when the solver restarts constantly and deletes learnt clauses eagerly") {
        checkAll(PropTestConfig(iterations = 300, seed = 54), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
            val weak = ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            withClue(text) {
                optimalAnswers(text, OptimizationStrategy.CORE_GUIDED, models = 0, AGGRESSIVE).toMap() shouldBe p.optimal(weak)
            }
        }
    }

    test("random weighted covering problems: both optimization strategies find the oracle's optimal answer sets and costs") {
        // Overlapping cores that need "at least 3 of the core" and more, and weights that split cores.
        checkAll(PropTestConfig(iterations = 300, seed = 55), coveringPrograms(3..8), atomCosts(), weakConstraints(3)) { p, costs, ws ->
            val weak = costs.take(p.atoms) + ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            val expected = p.optimal(weak)
            withClue(text) {
                for (strategy in OptimizationStrategy.entries) {
                    withClue(strategy) { optimalAnswers(text, strategy, models = 0).toMap() shouldBe expected }
                }
            }
        }
    }

    // Metamorphic properties: they need no oracle, so they also cover programs too large to brute-force.
    val larger = programs(disjunction = true, choice = true, aggregates = true, atomCount = 6..12, maxRules = 20)

    test("the optimal answer sets do not depend on the solver's restart and deletion settings") {
        val weak = Arb.list(Arb.bind(Arb.int(0..11), Arb.int(1..3), Arb.int(1..2)) { k, w, l -> Triple(k, w, l) }, 1..4)
        checkAll(PropTestConfig(iterations = 150, seed = 31), larger, weak) { p, ws ->
            val text = p.text + ws.joinToString("") { (k, w, l) -> "\n:~ a${k % p.atoms}. [$w@$l, $k]" }
            for (strategy in OptimizationStrategy.entries) {
                val all = SolveOptions(models = 0, optimizationStrategy = strategy)
                withClue("$strategy\n$text") { tunedAnswers(text, AGGRESSIVE, all) shouldBe answers(text, all) }
            }
        }
    }

    test("core-guided optimization and branch and bound find the same optimal answer sets on larger programs") {
        checkAll(PropTestConfig(iterations = 150, seed = 32), larger, weakConstraints(10)) { p, ws ->
            val text = p.text + "\n" + ws.joinToString("\n") { it.over(p.atoms).toString() }
            withClue(text) {
                val bb = optimalAnswers(text, OptimizationStrategy.BRANCH_AND_BOUND, models = 0)
                val core = optimalAnswers(text, OptimizationStrategy.CORE_GUIDED, models = 0)
                core.size shouldBe core.toSet().size
                core.toMap() shouldBe bb.toMap()
            }
        }
    }

    test("core-guided optimization and branch and bound find the same optimal answer sets on larger covering problems") {
        checkAll(PropTestConfig(iterations = 100, seed = 33), coveringPrograms(9..14), atomCosts(), weakConstraints(4)) { p, costs, ws ->
            val text = p.text + "\n" + (costs.take(p.atoms) + ws.map { it.over(p.atoms) }).joinToString("\n")
            withClue(text) {
                optimalAnswers(text, OptimizationStrategy.CORE_GUIDED, models = 0).toMap() shouldBe
                    optimalAnswers(text, OptimizationStrategy.BRANCH_AND_BOUND, models = 0).toMap()
            }
        }
    }

    test("the order of the rules does not change the answer sets") {
        checkAll(150, larger, Arb.long()) { p, seed ->
            val shuffled = p.rules.shuffled(Random(seed)).joinToString("\n")
            withClue(p.text + "\n---\n" + shuffled) { answers(shuffled) shouldBe answers(p.text) }
        }
    }

    test("a constraint on an atom keeps exactly the answer sets that satisfy it") {
        checkAll(150, larger, Arb.int(0..11), Arb.boolean()) { p, k, present ->
            val atom = "a${k % p.atoms}"
            val constraint = if (present) ":- not $atom." else ":- $atom."
            val expected = answers(p.text).filter { (atom in it.split(" ")) == present }.toSet()
            withClue(p.text + "\n" + constraint) { answers(p.text + "\n" + constraint) shouldBe expected }
        }
    }

    test("the simplified ground program has the same answer sets as the program") {
        // Auxiliary atoms (`__...`) introduced by rewriting are hidden in the original, not in the re-parsed text.
        fun visible(answers: Set<String>) = answers.map { a -> a.split(" ").filterNot { it.startsWith("__") }.joinToString(" ") }.toSet()
        checkAll(150, larger) { p ->
            val ground = kasp { Kasp.ground(p.text) }
            withClue(p.text + "\n---\n" + ground) { visible(answers(ground)) shouldBe answers(p.text) }
        }
    }

    // Parallel solving: with four threads the same answer sets must come out as from the oracle
    // (and so as with one thread), each exactly once, whatever the threads' timing.

    test("four threads enumerate exactly the oracle's answer sets, each once") {
        val kinds = listOf(
            41L to programs(disjunction = false, choice = false, aggregates = false),
            42L to programs(disjunction = true, choice = false, aggregates = false),
            43L to programs(disjunction = true, choice = true, aggregates = true),
        )
        val all = SolveOptions(models = 0, threads = 4)
        for ((seed, kind) in kinds) {
            checkAll(PropTestConfig(iterations = 200, seed = seed), kind) { p ->
                withClue(p.text) {
                    val found = answerList(p.text, all)
                    found.size shouldBe found.toSet().size
                    found.toSet() shouldBe p.oracle()
                    answers(p.text) shouldBe found.toSet()
                }
            }
        }
    }

    test("four threads enumerate the oracle's answer sets when the solvers restart and delete clauses constantly") {
        val all = SolveOptions(models = 0, threads = 4)
        for (tuning in listOf(AGGRESSIVE, NO_GLUE_GLUCOSE)) {
            checkAll(PropTestConfig(iterations = 150, seed = 44), programs(disjunction = true, choice = true, aggregates = true, atomCount = 4..8, maxRules = 10)) { p ->
                withClue("${tuning.restartPolicy}\n${p.text}") {
                    val found = answerList(p.text, all, tuning)
                    found.size shouldBe found.toSet().size
                    found.toSet() shouldBe p.oracle()
                }
            }
        }
    }

    test("a portfolio of four engines finds one of the oracle's answer sets, or none if there is none") {
        val one = SolveOptions(models = 1, threads = 4)
        for (tuning in listOf(SatTuning.DEFAULT, AGGRESSIVE)) {
            checkAll(PropTestConfig(iterations = 200, seed = 45), programs(disjunction = true, choice = true, aggregates = true, atomCount = 3..8, maxRules = 12)) { p ->
                withClue(p.text) {
                    val expected = p.oracle()
                    val found = answerList(p.text, one, tuning)
                    found.size shouldBe minOf(1, expected.size)
                    found.all { it in expected } shouldBe true
                }
            }
        }
    }

    test("a limit on the number of answer sets holds with four threads") {
        checkAll(PropTestConfig(iterations = 150, seed = 46), programs(disjunction = true, choice = true, aggregates = true, atomCount = 4..8, maxRules = 6), Arb.int(2..5)) { p, n ->
            withClue(p.text) {
                val expected = p.oracle()
                val found = answerList(p.text, SolveOptions(models = n, threads = 4))
                found.size shouldBe minOf(n, expected.size)
                found.toSet().size shouldBe found.size
                found.all { it in expected } shouldBe true
            }
        }
    }

    test("four threads find the oracle's optimal answer sets and costs with both strategies") {
        checkAll(PropTestConfig(iterations = 150, seed = 47), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
            val weak = ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            val expected = p.optimal(weak)
            for (strategy in OptimizationStrategy.entries) {
                for (tuning in listOf(SatTuning.DEFAULT, AGGRESSIVE)) {
                    withClue("$strategy\n$text") {
                        val found = costedAnswerList(text, SolveOptions(models = 0, optimizationStrategy = strategy, threads = 4), tuning)
                        found.size shouldBe found.toMap().size
                        found.toMap() shouldBe expected
                        // One optimal answer set: any of them, at the optimal cost.
                        val first = costedAnswerList(text, SolveOptions(models = 1, optimizationStrategy = strategy, threads = 4), tuning)
                        first.size shouldBe minOf(1, expected.size)
                        first.forEach { (answer, cost) -> expected[answer] shouldBe cost }
                    }
                }
            }
        }
    }

    test("four threads find the oracle's optimal answer sets of weighted covering problems") {
        checkAll(PropTestConfig(iterations = 150, seed = 48), coveringPrograms(3..8), atomCosts(), weakConstraints(3)) { p, costs, ws ->
            val weak = costs.take(p.atoms) + ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            val expected = p.optimal(weak)
            for (strategy in OptimizationStrategy.entries) {
                withClue("$strategy\n$text") {
                    val found = costedAnswerList(text, SolveOptions(models = 0, optimizationStrategy = strategy, threads = 4))
                    found.size shouldBe found.toMap().size
                    found.toMap() shouldBe expected
                }
            }
        }
    }

    test("one thread and four threads agree on larger programs: answer sets, optimal answer sets and costs") {
        checkAll(PropTestConfig(iterations = 100, seed = 49), larger, weakConstraints(8)) { p, ws ->
            val weak = "\n" + ws.joinToString("\n") { it.over(p.atoms).toString() }
            withClue(p.text + weak) {
                val plain = answerList(p.text, SolveOptions(models = 0, threads = 4))
                plain.size shouldBe plain.toSet().size
                plain.toSet() shouldBe answers(p.text)
                for (mode in listOf(Optimization.OPTIMAL, Optimization.IGNORE, Optimization.IMPROVING)) {
                    val sequential = costedAnswerList(p.text + weak, SolveOptions(models = 0, optimization = mode))
                    val parallel = costedAnswerList(p.text + weak, SolveOptions(models = 0, optimization = mode, threads = 4))
                    withClue(mode) {
                        if (mode == Optimization.IMPROVING) {
                            parallel.lastOrNull()?.second shouldBe sequential.lastOrNull()?.second
                        } else {
                            parallel.size shouldBe sequential.size
                            parallel.toMap() shouldBe sequential.toMap()
                        }
                    }
                }
            }
        }
    }

    test("one thread and four threads find the same optimal cost of larger covering problems") {
        checkAll(PropTestConfig(iterations = 60, seed = 50), coveringPrograms(9..14), atomCosts(), weakConstraints(4)) { p, costs, ws ->
            val text = p.text + "\n" + (costs.take(p.atoms) + ws.map { it.over(p.atoms) }).joinToString("\n")
            withClue(text) {
                val expected = optimalAnswers(text, OptimizationStrategy.CORE_GUIDED, models = 0).toMap()
                for (strategy in OptimizationStrategy.entries) {
                    costedAnswerList(text, SolveOptions(models = 0, optimizationStrategy = strategy, threads = 4)).toMap() shouldBe expected
                    costedAnswerList(text, SolveOptions(models = 1, optimizationStrategy = strategy, threads = 4)).map { it.second }.toSet() shouldBe
                        expected.values.toSet()
                }
            }
        }
    }
})

private enum class Kind { RULE, CHOICE, CONSTRAINT }

private data class Count(val atoms: List<Int>, val op: String, val bound: Int) {
    fun holds(m: Set<Int>): Boolean {
        val c = atoms.count { it in m }
        return when (op) {
            "<" -> c < bound
            ">=" -> c >= bound
            "=" -> c == bound
            else -> c != bound
        }
    }

    override fun toString(): String = "#count{" + atoms.joinToString(";") { "a$it : a$it" } + "} $op $bound"
}

private data class GenRule(val kind: Kind, val head: List<Int>, val pos: List<Int>, val neg: List<Int>, val count: Count?) {
    fun body(): String = (pos.map { "a$it" } + neg.map { "not a$it" } + listOfNotNull(count?.toString())).joinToString(", ")

    override fun toString(): String {
        val b = body()
        val h = when (kind) {
            Kind.RULE -> head.joinToString(" | ") { "a$it" }
            Kind.CHOICE -> "{a${head.single()}}"
            Kind.CONSTRAINT -> ""
        }
        return when {
            b.isEmpty() -> "$h."
            h.isEmpty() -> ":- $b."
            else -> "$h :- $b."
        }
    }
}

private class GenProgram(val atoms: Int, val rules: List<GenRule>) {
    val text: String = rules.joinToString("\n")

    override fun toString(): String = text

    private fun bodyTrue(r: GenRule, m: Set<Int>) =
        r.pos.all { it in m } && r.neg.none { it in m } && (r.count?.holds(m) ?: true)

    private fun isModel(m: Set<Int>) = rules.all { r ->
        when (r.kind) {
            Kind.RULE -> !bodyTrue(r, m) || r.head.any { it in m }
            Kind.CHOICE -> true
            Kind.CONSTRAINT -> !bodyTrue(r, m)
        }
    }

    /** Does [sub] satisfy the reduct of the program w.r.t. [m]? */
    private fun satisfiesReduct(sub: Set<Int>, m: Set<Int>) = rules.all { r ->
        // Rules whose negative part (or aggregate) is false in m are deleted from the reduct.
        if (r.neg.any { it in m } || r.count?.holds(m) == false) return@all true
        val posTrue = r.pos.all { it in sub }
        when (r.kind) {
            Kind.RULE -> !posTrue || r.head.any { it in sub }
            Kind.CHOICE -> r.head.single() !in m || !posTrue || r.head.single() in sub
            Kind.CONSTRAINT -> true
        }
    }

    fun oracle(): Set<String> = oracleModels().mapTo(HashSet()) { render(it) }

    /**
     * The optimal answer sets with their cost per level (zero costs left out), by brute force:
     * the cost of a level sums the weights of the distinct `(weight, level, terms)` tuples of
     * violated weak constraints (ASP-Core-2), and levels compare from the highest.
     */
    fun optimal(weak: List<GenWeak>): Map<String, Map<Long, Long>> {
        val levels = weak.map { it.level.toLong() }.distinct().sortedDescending()
        val costs = oracleModels().associate { m ->
            val cost = weak.filter { it.violatedBy(m) }.map { Triple(it.weight, it.level, it.key) }.toSet()
                .groupBy { it.second.toLong() }.mapValues { (_, ts) -> ts.sumOf { it.first.toLong() } }.filterValues { it != 0L }
            render(m) to cost
        }
        val key = { c: Map<Long, Long> -> levels.map { c[it] ?: 0L } }
        val best = costs.values.map(key).minWithOrNull { a, b -> a.zip(b).map { (x, y) -> x.compareTo(y) }.firstOrNull { it != 0 } ?: 0 }
        return costs.filterValues { key(it) == best }
    }

    private fun render(m: Set<Int>): String = m.map { "a$it" }.sorted().joinToString(" ")

    private fun oracleModels(): List<Set<Int>> {
        val result = ArrayList<Set<Int>>()
        for (mask in 0 until (1 shl atoms)) {
            val m = (0 until atoms).filter { mask and (1 shl it) != 0 }.toSet()
            if (!isModel(m)) continue
            val elements = m.toList()
            val minimal = (0 until (1 shl elements.size) - 1).none { subMask ->
                val sub = elements.filterIndexed { i, _ -> subMask and (1 shl i) != 0 }.toSet()
                satisfiesReduct(sub, m)
            }
            if (minimal) result += m
        }
        return result
    }
}

/** A weak constraint `:~ body. [weight@level, key]`; atoms are taken modulo the program's atom count by [over]. */
private data class GenWeak(val pos: List<Int>, val neg: List<Int>, val weight: Int, val level: Int, val key: Int?) {
    fun over(atoms: Int) = copy(pos = pos.map { it % atoms }.distinct(), neg = neg.map { it % atoms }.distinct())

    fun violatedBy(m: Set<Int>): Boolean = pos.all { it in m } && neg.none { it in m }

    override fun toString(): String {
        val body = (pos.map { "a$it" } + neg.map { "not a$it" }).joinToString(", ")
        return ":~ $body. [$weight@$level${key?.let { ", k$it" } ?: ""}]"
    }
}

/**
 * Up to [max] weak constraints over atoms `a0..a11`: levels 1 to 3, weights -2 to 3, and few
 * distinct terms, so that different weak constraints often share a tuple.
 */
private fun weakConstraints(max: Int): Arb<List<GenWeak>> {
    val literals = Arb.list(Arb.bind(Arb.int(0..11), Arb.boolean()) { a, positive -> a to positive }, 1..2)
    val weak = Arb.bind(literals, Arb.int(-2..3), Arb.int(1..3), Arb.int(0..2).orNull(0.3)) { lits, w, l, k ->
        GenWeak(lits.filter { it.second }.map { it.first }, lits.filterNot { it.second }.map { it.first }, w, l, k)
    }
    return Arb.list(weak, 1..max)
}

/** A cost for each of the atoms `a0..a13`: `:~ ai. [w@l, ai]` with weights 1 to 4 on one or two levels. */
private fun atomCosts(): Arb<List<GenWeak>> =
    Arb.list(Arb.bind(Arb.int(1..4), Arb.int(1..2)) { w, l -> w to l }, 14..14).map { costs ->
        costs.mapIndexed { i, (w, l) -> GenWeak(listOf(i), emptyList(), w, l, 10 + i) }
    }

/**
 * Weighted covering problems: every atom is a free choice, constraints `:- not a, not b.` require
 * one of a few atoms, and `:- #count{...} < k.` at least k of a group.
 */
private fun coveringPrograms(atomCount: IntRange): Arb<GenProgram> = arbitrary { rs ->
    val r: Random = rs.random
    val atoms = r.nextInt(atomCount.first, atomCount.last + 1)
    fun distinctAtoms(n: Int) = (0 until atoms).shuffled(r).take(n)
    val choices = List(atoms) { GenRule(Kind.CHOICE, listOf(it), emptyList(), emptyList(), null) }
    val clauses = List(r.nextInt(1, atoms + 2)) {
        GenRule(Kind.CONSTRAINT, emptyList(), emptyList(), distinctAtoms(r.nextInt(1, minOf(3, atoms) + 1)), null)
    }
    val counts = List(r.nextInt(0, 3)) {
        val group = distinctAtoms(r.nextInt(2, atoms + 1))
        GenRule(Kind.CONSTRAINT, emptyList(), emptyList(), emptyList(), Count(group, "<", r.nextInt(2, group.size + 1)))
    }
    GenProgram(atoms, choices + clauses + counts)
}

private fun programs(
    disjunction: Boolean,
    choice: Boolean,
    aggregates: Boolean,
    atomCount: IntRange = 2..6,
    maxRules: Int = 8,
): Arb<GenProgram> = arbitrary { rs ->
    val r: Random = rs.random
    val atoms = r.nextInt(atomCount.first, atomCount.last + 1)
    fun atom() = r.nextInt(atoms)
    fun distinctAtoms(n: Int) = (0 until atoms).shuffled(r).take(n)
    val rules = List(r.nextInt(1, maxRules + 1)) {
        val roll = r.nextInt(100)
        val kind = when {
            choice && roll < 15 -> Kind.CHOICE
            roll >= 85 -> Kind.CONSTRAINT
            else -> Kind.RULE
        }
        val head = when (kind) {
            Kind.RULE -> if (disjunction && r.nextInt(100) < 35) distinctAtoms(r.nextInt(2, minOf(3, atoms) + 1)) else listOf(atom())
            Kind.CHOICE -> listOf(atom())
            Kind.CONSTRAINT -> emptyList()
        }
        val pos = List(r.nextInt(if (kind == Kind.CONSTRAINT) 1 else 0, 3)) { atom() }.distinct()
        val neg = List(r.nextInt(0, 3)) { atom() }.distinct()
        val count = if (aggregates && kind == Kind.CONSTRAINT && r.nextBoolean()) {
            Count(distinctAtoms(r.nextInt(1, atoms + 1)), listOf("<", ">=", "=", "!=").random(r), r.nextInt(0, 3))
        } else {
            null
        }
        GenRule(kind, head, pos, neg, count)
    }
    GenProgram(atoms, rules)
}
