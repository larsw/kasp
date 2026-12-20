package io.kasp

import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.syntax.parseProgram
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldNotContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.RandomSource
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.checkAll

/**
 * Intervals in every position (issue #30): a rule, or an element of a choice or aggregate, stands for
 * one per value of its intervals, as for the alternatives of a pool. The expected answer sets and
 * costs are those of clingo 5.6.2.
 */
internal class IntervalSpec : FunSpec({

    fun check(vararg cases: Pair<String, Set<String>>) = cases.forEach { (program, expected) ->
        withClue(program) { answers(program) shouldBe expected }
    }

    /** The cost of each answer set (per level, highest first). */
    fun costs(program: String, models: Int = 0): Map<String, List<Long>> =
        kasp { Kasp.solve(program, SolveOptions(models, Optimization.IGNORE)).associate { a -> a.toString() to a.cost.map { it.value } } }

    test("the condition of a choice element holds for some value of its interval (issue #30)") {
        check(
            "{p : q(1..2)}. q(1)." to setOf("q(1)", "p q(1)"),
            "{p : q(1..2)}. q(3)." to setOf("q(3)"),
            "{p : q(2..1)}. q(1)." to setOf("q(1)"),
            "{p : not q(1..2)}. q(1)." to setOf("q(1)", "p q(1)"),
            "{p : not q(1..2)}. q(1). q(2)." to setOf("q(1) q(2)"),
            "{p : not q(2..1)}." to setOf(""),
            "{p(X) : q(X), r(1..X)}. q(1). q(2). r(2)." to setOf("q(1) q(2) r(2)", "p(2) q(1) q(2) r(2)"),
            "{p(X) : q(X), X < 1..2}. q(1). q(2)." to setOf("q(1) q(2)", "p(1) q(1) q(2)"),
            "{p(1;2) : q(1..2;5)}. q(5)." to setOf("q(5)", "p(1) q(5)", "p(2) q(5)", "p(1) p(2) q(5)"),
            "{p : q((1;3)..(2;4))}. q(4)." to setOf("q(4)", "p q(4)"),
        )
    }

    test("a condition with an interval is seen when its atom is derived later (issues #25, #30)") {
        check(
            "{p : q(0..1)}. q(1) :- p. q(0) :- t. {t}." to setOf("", "q(0) t", "p q(0) q(1) t"),
            "{r : q(1..2)}. q(1) :- r. q(2) :- t. t." to setOf("q(2) t", "q(1) q(2) r t"),
        )
    }

    test("bounds count the atoms an interval stands for, once each") {
        check(
            "1 {p(1..2)} 1." to setOf("p(1)", "p(2)"),
            "1 {p(X,1..2)} 1 :- q(X). q(1)." to setOf("p(1,1) q(1)", "p(1,2) q(1)"),
            "2 {p((1..2)/2)}." to setOf("p(0) p(1)"),
            "2 {p : q(1..2)}. q(1). q(2)." to emptySet(),
            "1 {p(1..2) : q(1..2)} 1. q(2)." to setOf("p(1) q(2)", "p(2) q(2)"),
        )
    }

    test("a rule holds for every value of an interval in the bounds of its head") {
        check(
            "1..2 {a; b; c}." to setOf("a b", "a c", "b c", "a b c"),
            "{a; b; c} 1..2." to setOf("", "a", "b", "c"),
            "{a; b} = 1..2." to emptySet(),
        )
    }

    test("a body literal with an interval holds for some value, negated or not") {
        check(
            "{q(1..3)}. :- not q(3). a :- q(1..2)." to setOf("q(3)", "a q(1) q(3)", "a q(2) q(3)", "a q(1) q(2) q(3)"),
            "{q(1..2)}. a :- not q(1..2)." to setOf("a", "a q(1)", "a q(2)", "q(1) q(2)"),
            "{q(1..2)}. :- not q(1..2)." to setOf("q(1) q(2)"),
            "a :- q(2..1). b :- not q(2..1). q(1)." to setOf("q(1)"),
            "a(X) :- q(X,f(1..X)). q(1,f(1)). q(1,f(2)). q(2,f(3)). #show a/1." to setOf("a(1)"),
            "a(X) :- q(X+1,1..2). q(1,2). q(2,3). #show a/1." to setOf("a(0)"),
            "a :- q(1..(2..3)). q(3)." to setOf("a q(3)"),
            "a :- q(|(-1)..0|). b :- q(-(1..2)). q(1)." to setOf("a q(1)"),
            "a :- not q(1..2,_). q(1,5)." to setOf("a q(1,5)"),
            "a :- not q(1..2,_). q(1,5). q(2,6)." to setOf("q(1,5) q(2,6)"),
            "a(1..2,X) :- X = 1..2, not q(X..2). q(2)." to setOf("a(1,1) a(2,1) q(2)"),
        )
    }

    test("a comparison with an interval holds if it does for some value") {
        check(
            "a :- 1..3 < 2. b :- 1..3 < 1. c :- 1 != 1..1. d :- 1 != 1..2. e :- 2..3 = 1..2." to setOf("a d e"),
            "a(X) :- X = 1..3, X != 2..3." to setOf("a(1) a(2) a(3)"),
            "a(X) :- X = 1..3, X < 2..3." to setOf("a(1) a(2)"),
            "a(X) :- X+1 = 1..3. b(X) :- 1..2 = X-1." to setOf("a(0) a(1) a(2) b(2) b(3)"),
            "a(X) :- X = 1..3, 2 = 1..X." to setOf("a(2) a(3)"),
            "a :- q(1..X), r(X). q(3). r(2)." to setOf("q(3) r(2)"),
            "a :- q(1..X), r(X). q(2). r(3)." to setOf("a q(2) r(3)"),
        )
    }

    test("the elements of an aggregate") {
        check(
            "a :- #count{ 1..3 } = 3. b :- #sum{ 1..2 } = 3." to setOf("a b"),
            "{c}. a :- #count{ 1..3 : c } = 3." to setOf("", "a c"),
            "{q(1..2)}. a :- #count{ X : q(X), q(1..2) } >= 2." to setOf("", "q(1)", "q(2)", "a q(1) q(2)"),
            "{q(1..2)}. a :- #sum{ X : q(X), not q(1..2) } >= 2." to setOf("", "q(1)", "a q(2)", "q(1) q(2)"),
            "a(X) :- X = #sum{ 1..Y,Y : q(Y) }. q(1). q(2). q(3). #show a/1." to setOf("a(10)"),
            "a(X) :- X = #count{ Y : q(Y,1..2) }. q(1,1). q(1,2). q(2,3). #show a/1." to setOf("a(1)"),
        )
    }

    test("the guards of an aggregate: the rule holds for some value") {
        check(
            "{q(1..3)}. :- not q(1). :- not q(2). a :- #count{ X : q(X) } = 1..2." to setOf("a q(1) q(2)", "q(1) q(2) q(3)"),
            "{b}. a :- 1..2 = #count{ 0; 1 : b }. c :- not #count{ 0; 1 : b } = 1..2. #show a/0. #show c/0." to setOf("a c"),
            "{b}. a :- 2..3 <= #count{ 0; 1 : b }." to setOf("", "a b"),
            "a(X) :- X = 1..2, X = #count{ Y : q(Y) }. q(5)." to setOf("a(1) q(5)"),
            "{a(1)}. a(2) :- #count{ X : a(X) } >= 1..2." to setOf("", "a(1) a(2)"),
            // The interval binds the value of the aggregate, which is not assigned: 100,001 sums are no error.
            "{q(0..17)}. a :- #sum{ 2**X : q(X) } = 0..1. :- q(X), X > 0." to setOf("a", "a q(0)"),
        )
    }

    test("weak constraints and #minimize count every value") {
        costs("{q(1..3)}. :- q(3). :~ q(1..2). [1]") shouldBe
            mapOf("" to listOf(0L), "q(1)" to listOf(1L), "q(2)" to listOf(1L), "q(1) q(2)" to listOf(1L))
        costs("{q}. :~ q. [1..2@1..2,1..2]") shouldBe mapOf("" to listOf(0L, 0L), "q" to listOf(6L, 6L))
        costs("{q(1..2)}. :~ not q(1..2). [1]") shouldBe
            mapOf("" to listOf(1L), "q(1)" to listOf(1L), "q(2)" to listOf(1L), "q(1) q(2)" to listOf(0L))
        costs("{q(1..2)}. #minimize{ X,1..2 : not q(1..2), q(X) }.") shouldBe
            mapOf("" to listOf(0L), "q(1)" to listOf(2L), "q(2)" to listOf(4L), "q(1) q(2)" to listOf(0L))
        costs("{q(1..2)}. #maximize{ 1,1..2 : q(1..2) }.") shouldBe
            mapOf("" to listOf(0L), "q(1)" to listOf(-2L), "q(2)" to listOf(-2L), "q(1) q(2)" to listOf(-2L))
    }

    test("heads: every value for a single atom, a rule per value for a disjunction") {
        check(
            "p(1..2)." to setOf("p(1) p(2)"),
            "p(1..(2..3))." to setOf("p(1) p(2) p(3)"),
            "p(1..2) | q." to setOf("p(1) p(2)", "q"),
            "p(1..2) | q(1..2)." to setOf("p(1) p(2)", "q(1) q(2)"),
            "p(1..2) | q :- r(1..2). r(2)." to setOf("p(1) p(2) r(2)", "q r(2)"),
            "p(2..1) | q." to setOf(""),
        )
    }

    test("#external") {
        check(
            "#external p(1..3) : q(1..2). [true] q(1)." to setOf("p(1) p(2) p(3) q(1)"),
            "#external p(X) : q(X,1..2). [free] q(1,2). q(2,3)." to setOf("q(1,2) q(2,3)", "p(1) q(1,2) q(2,3)"),
        )
    }

    test("an interval binds no variable of its bounds, and messages show the rule as written") {
        listOf(
            "a(X) :- q(1..X). q(1)." to "unsafe variable(s) X in rule: a(X) :- q(1..X).",
            "{p : q(1..X)}. q(1)." to "unsafe variable(s) X in rule: {p:q(1..X)}.",
            "a :- #count{ 1..Y : q(Z) } > 0, not b. q(1)." to "unsafe variable(s) Y in rule: a :- #count{1..Y:q(Z)}>0, not b.",
            "p(1..X) | q. " to "unsafe variable(s) X in rule: p(1..X) | q.",
            ":~ q(1..X). [1..2]" to "unsafe variable(s) X in rule: :~ q(1..X). [1..2@0]",
        ).forEach { (program, message) ->
            withClue(program) { either { Kasp.solve(program) }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>().message shouldBe message }
        }
        either { Kasp.solve("1 {p(1..X)} 1.") }.shouldBeLeft().message shouldNotContain "#R"
        either { Kasp.solve("a :- 1..2 < X+Y, q(1..X).") }.shouldBeLeft().message shouldNotContain "#R"
        either { Kasp.solve("a :- q(name: 1..2).") }.shouldBeLeft().message shouldNotContain "#R"
    }

    test("random programs: an interval has the answer sets and costs of the pool of its values, on any number of threads") {
        checkAll(fuzz(1500, seed = 30_001), intervalPrograms()) { template ->
            val program = template.withIntervals()
            withClue(program) {
                // Of the few programs with more answer sets than that, only their number is compared.
                val limit = 1000
                val expected = costs(template.withPools(), limit)
                val actual = costs(program, limit)
                if (expected.size < limit) actual shouldBe expected else actual.size shouldBe limit
                val ground = kasp { groundText(parseProgram(program), GroundParallelism()) }
                kasp { groundText(parseProgram(program), GroundParallelism(3, minWork = 0, partWork = 1, adaptive = false)) } shouldBe ground
            }
        }
    }
})

/** A program in which `<lo,hi>` stands for the values from lo to hi. */
private class IntervalTemplate(val text: String) {
    private fun replace(f: (Int, Int) -> String) = Regex("<(\\d),(\\d)>").replace(text) { m -> f(m.groupValues[1].toInt(), m.groupValues[2].toInt()) }

    fun withIntervals(): String = replace { lo, hi -> "($lo..$hi)" }

    fun withPools(): String = replace { lo, hi -> (lo..hi).joinToString(";", "(", ")") }

    override fun toString(): String = withIntervals()
}

/** Small programs with an interval in about every other argument, in every position, often recursive. */
private fun intervalPrograms(): Arb<IntervalTemplate> = arbitrary { rs: RandomSource ->
    val r = rs.random
    fun chance(percent: Int) = r.nextInt(100) < percent
    fun values() = r.nextInt(0, 3).let { "<$it,${it + r.nextInt(0, 3)}>" }
    fun argument(variable: String?): String = when {
        chance(50) -> if (chance(15)) "${values()}*2" else values()
        variable != null && chance(60) -> variable
        else -> "${r.nextInt(0, 3)}"
    }
    fun atom(variable: String?): String =
        if (chance(20)) "e(${argument(variable)},${argument(variable)})" else "${"pqr"[r.nextInt(3)]}(${argument(variable)})"
    fun literal(variable: String?): String = when (r.nextInt(10)) {
        in 0..4 -> atom(variable)
        in 5..7 -> "not ${atom(variable)}"
        else -> "${argument(variable)} ${listOf("=", "!=", "<", ">=").random(r)} ${values()}"
    }
    fun aggregate(variable: String?): String {
        val elements = List(r.nextInt(1, 3)) {
            if (chance(50)) "Y${if (chance(40)) ",${values()}" else ""} : ${"pqr"[r.nextInt(3)]}(Y), ${literal("Y")}" else "${argument(variable)} : ${literal(variable)}"
        }
        val negation = if (chance(15)) "not " else ""
        return "$negation${listOf("#count", "#sum", "#min", "#max").random(r)}{ ${elements.joinToString("; ")} } ${listOf("=", "<=", ">=").random(r)} ${argument(variable)}"
    }
    fun rule(): String {
        val variable = if (chance(50)) "X" else null
        val body = listOfNotNull(variable?.let { "d(X)" }) + List(r.nextInt(0, 3)) { if (chance(75)) literal(variable) else aggregate(variable) }
        fun element() = atom(variable) + if (chance(70)) " : ${literal(variable)}" else ""
        val choice = "{ ${List(r.nextInt(1, 3)) { element() }.joinToString("; ")} }"
        val head = when (r.nextInt(10)) {
            in 0..2 -> choice
            3 -> "${argument(variable)} <= $choice"
            4 -> "$choice <= ${argument(variable)}"
            5 -> "${atom(variable)} | ${atom(variable)}"
            6 -> ""
            else -> atom(variable)
        }
        return if (body.isEmpty()) "${head.ifEmpty { "t" }}." else "$head :- ${body.joinToString(", ")}."
    }
    val weak = if (chance(30)) listOf(":~ ${literal("X")}, d(X). [${argument("X")}@${listOf("1", "<1,2>").random(r)},${argument("X")}]") else emptyList()
    IntervalTemplate((listOf("d(0..2).", "{ ${atom(null)} }.") + List(r.nextInt(1, 4)) { rule() } + weak).joinToString("\n"))
}
