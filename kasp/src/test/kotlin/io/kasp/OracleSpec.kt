package io.kasp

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

    // Metamorphic properties: they need no oracle, so they also cover programs too large to brute-force.
    val larger = programs(disjunction = true, choice = true, aggregates = true, atomCount = 6..12, maxRules = 20)

    test("the optimal answer sets do not depend on the solver's restart and deletion settings") {
        val weak = Arb.list(Arb.bind(Arb.int(0..11), Arb.int(1..3), Arb.int(1..2)) { k, w, l -> Triple(k, w, l) }, 1..4)
        checkAll(PropTestConfig(iterations = 150, seed = 31), larger, weak) { p, ws ->
            val text = p.text + ws.joinToString("") { (k, w, l) -> "\n:~ a${k % p.atoms}. [$w@$l, $k]" }
            val all = SolveOptions(models = 0)
            withClue(text) { tunedAnswers(text, AGGRESSIVE, all) shouldBe answers(text, all) }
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

    fun oracle(): Set<String> {
        val result = HashSet<String>()
        for (mask in 0 until (1 shl atoms)) {
            val m = (0 until atoms).filter { mask and (1 shl it) != 0 }.toSet()
            if (!isModel(m)) continue
            val elements = m.toList()
            val minimal = (0 until (1 shl elements.size) - 1).none { subMask ->
                val sub = elements.filterIndexed { i, _ -> subMask and (1 shl i) != 0 }.toSet()
                satisfiesReduct(sub, m)
            }
            if (minimal) result += m.map { "a$it" }.sorted().joinToString(" ")
        }
        return result
    }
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
