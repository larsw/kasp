package io.kasp

import io.kasp.solve.SatTuning
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.checkAll
import kotlin.random.Random

/**
 * Cross-checks unfounded-set propagation against a brute-force oracle on random programs that are
 * larger and more loop-heavy than [OracleSpec]'s: up to 12 atoms, many positive rules (so that
 * the positive dependency graph has big strongly connected components with several ways into
 * them), choices, and constraints, some of which force atoms to be true (`:- not a.`, as in a
 * reachability encoding) and some of which count. The oracle checks every candidate set against
 * the least model of its reduct, which is the answer set semantics for programs without
 * disjunction.
 */
internal class LoopOracleSpec : FunSpec({

    test("loop-heavy programs agree with the least-model oracle") {
        checkAll(PropTestConfig(iterations = 300, seed = 4242), loopPrograms()) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("loop-heavy programs agree with the oracle under eager restarts and clause deletion") {
        for (tuning in listOf(AGGRESSIVE, NO_GLUE_GLUCOSE)) {
            checkAll(PropTestConfig(iterations = 150, seed = 4343), loopPrograms()) { p ->
                withClue("${tuning.restartPolicy}\n${p.text}") { tunedAnswers(p.text, tuning) shouldBe p.oracle() }
            }
        }
    }

    test("loop-heavy programs agree with the oracle with seeded, randomised search") {
        val tuning = SatTuning(seed = 17, randomDecisions = 0.2, restartBase = 2, initialMaxLearnts = 5.0)
        checkAll(PropTestConfig(iterations = 150, seed = 4444), loopPrograms()) { p ->
            withClue(p.text) { tunedAnswers(p.text, tuning) shouldBe p.oracle() }
        }
    }

    test("loop-heavy programs: four threads enumerate the same answer sets") {
        checkAll(PropTestConfig(iterations = 60, seed = 4545), loopPrograms()) { p ->
            withClue(p.text) { answerList(p.text, SolveOptions(models = 0, threads = 4)).toSet() shouldBe p.oracle() }
        }
    }
})

/** A normal rule `head :- pos, not neg.`, a choice `{head} :- pos, not neg.`, or a constraint. */
private data class LoopRule(val head: Int?, val choice: Boolean, val pos: List<Int>, val neg: List<Int>, val count: Pair<List<Int>, Int>?) {
    fun bodyHolds(m: Set<Int>): Boolean =
        pos.all { it in m } && neg.none { it in m } && (count == null || count.first.count { it in m } >= count.second)

    override fun toString(): String {
        val body = pos.map { "a$it" } + neg.map { "not a$it" } +
            listOfNotNull(count?.let { (atoms, k) -> "#count{" + atoms.joinToString(";") { "a$it : a$it" } + "} >= $k" })
        val h = when {
            head == null -> ""
            choice -> "{a$head}"
            else -> "a$head"
        }
        return when {
            body.isEmpty() -> "$h."
            h.isEmpty() -> ":- ${body.joinToString(", ")}."
            else -> "$h :- ${body.joinToString(", ")}."
        }
    }
}

private class LoopProgram(val atoms: Int, val rules: List<LoopRule>) {
    val text: String = rules.joinToString("\n")

    override fun toString(): String = text

    /** The least model of the reduct of the program with respect to [m]. */
    private fun leastModelOfReduct(m: Set<Int>): Set<Int> {
        val reduct = rules.filter { r ->
            r.head != null && r.neg.none { it in m } && (r.count == null || r.count.first.count { it in m } >= r.count.second) &&
                (!r.choice || r.head in m)
        }
        val model = HashSet<Int>()
        var changed = true
        while (changed) {
            changed = false
            for (r in reduct) if (r.head!! !in model && r.pos.all { it in model }) {
                model += r.head
                changed = true
            }
        }
        return model
    }

    fun oracle(): Set<String> = (0 until (1 shl atoms)).mapNotNull { mask ->
        val m = (0 until atoms).filter { mask and (1 shl it) != 0 }.toSet()
        val answer = rules.none { it.head == null && it.bodyHolds(m) } && leastModelOfReduct(m) == m
        if (answer) m.map { "a$it" }.sorted().joinToString(" ") else null
    }.toSet()
}

/**
 * Programs over 6 to 12 atoms: a few choices, many positive rules whose bodies mostly use other
 * atoms positively (loops), a few negative literals, and constraints.
 */
private fun loopPrograms(): Arb<LoopProgram> = arbitrary { rs ->
    val r: Random = rs.random
    val atoms = r.nextInt(6, 13)
    fun atom() = r.nextInt(atoms)
    val rules = ArrayList<LoopRule>()
    repeat(r.nextInt(1, 5)) { rules += LoopRule(atom(), true, emptyList(), List(r.nextInt(0, 2)) { atom() }, null) }
    repeat(r.nextInt(atoms, 3 * atoms)) {
        val head = atom()
        val pos = List(r.nextInt(1, 3)) { atom() }.distinct()
        val neg = if (r.nextInt(100) < 15) listOf(atom()) else emptyList()
        rules += LoopRule(head, r.nextInt(100) < 20, pos, neg, null)
    }
    repeat(r.nextInt(0, 3)) { rules += LoopRule(null, false, emptyList(), listOf(atom()), null) }
    repeat(r.nextInt(0, 3)) {
        val pos = List(r.nextInt(0, 2)) { atom() }
        val neg = List(r.nextInt(if (pos.isEmpty()) 1 else 0, 2)) { atom() }
        rules += LoopRule(null, false, pos, neg, null)
    }
    if (r.nextBoolean()) {
        val group = (0 until atoms).shuffled(r).take(r.nextInt(2, atoms + 1))
        // At most k - 1 atoms of the group.
        rules += LoopRule(null, false, emptyList(), emptyList(), group to r.nextInt(2, group.size + 2))
    }
    LoopProgram(atoms, rules.shuffled(r))
}
