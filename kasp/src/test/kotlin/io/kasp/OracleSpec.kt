package io.kasp

import arrow.core.raise.either
import io.kasp.ground.GroundParallelism
import io.kasp.solve.SatTuning
import io.kasp.syntax.parseProgram
import io.kotest.assertions.withClue
import io.kotest.common.ExperimentalKotest
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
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
        checkAll(fuzz(400, 1234), programs(disjunction = false, choice = false, aggregates = false)) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("random disjunctive programs agree with the oracle") {
        checkAll(fuzz(400, 99), programs(disjunction = true, choice = false, aggregates = false)) { p ->
            withClue(p.text) { answers(p.text) shouldBe p.oracle() }
        }
    }

    test("random programs with undefined arithmetic agree with the oracle, on any number of threads (issue #33)") {
        checkAll(fuzz(1500, 33), partialPrograms()) { p ->
            withClue(p.text) {
                answers(p.text) shouldBe p.oracle()
                val ground = kasp { groundText(parseProgram(p.text), GroundParallelism()) }
                kasp { groundText(parseProgram(p.text), GroundParallelism(3, minWork = 0, partWork = 1, adaptive = false)) } shouldBe ground
            }
        }
    }

    test("random programs with choices, constraints and #count agree with the oracle") {
        checkAll(fuzz(400, 7), programs(disjunction = true, choice = true, aggregates = true)) { p ->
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
            checkAll(fuzz(300, seed), kind) { p ->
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
                checkAll(fuzz(200, seed), kind) { p ->
                    withClue("${tuning.restartPolicy}\n${p.text}") { tunedAnswers(p.text, tuning) shouldBe p.oracle() }
                }
            }
        }
    }

    test("both optimization strategies agree with the oracle when no learnt clause is a glue clause") {
        checkAll(fuzz(200, 56), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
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
            checkAll(fuzz(300, seed), kind, weakConstraints(6)) { p, ws ->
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
        checkAll(fuzz(300, 54), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
            val weak = ws.map { it.over(p.atoms) }
            val text = p.text + "\n" + weak.joinToString("\n")
            withClue(text) {
                optimalAnswers(text, OptimizationStrategy.CORE_GUIDED, models = 0, AGGRESSIVE).toMap() shouldBe p.optimal(weak)
            }
        }
    }

    test("random weighted covering problems: both optimization strategies find the oracle's optimal answer sets and costs") {
        // Overlapping cores that need "at least 3 of the core" and more, and weights that split cores.
        checkAll(fuzz(300, 55), coveringPrograms(3..8), atomCosts(), weakConstraints(3)) { p, costs, ws ->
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

    test("random programs with recursive convex aggregates agree with the oracle (Ferraris' semantics)") {
        for ((seed, disjunction) in listOf(61L to false, 62L to true)) {
            checkAll(fuzz(400, seed), aggregatePrograms(disjunction, convex = true)) { p ->
                withClue(p.text) { answers(p.text) shouldBe p.oracle() }
            }
        }
    }

    test("recursive aggregates agree with the oracle when the solver restarts constantly and deletes learnt clauses eagerly") {
        checkAll(fuzz(200, 63), aggregatePrograms(disjunction = true, convex = true)) { p ->
            withClue(p.text) { tunedAnswers(p.text, NO_GLUE) shouldBe p.oracle() }
        }
    }

    test("#min and #max over weights and bounds of every type agree with the oracle, recursive or not (issue #28)") {
        for ((seed, disjunction) in listOf(68L to false, 69L to true)) {
            checkAll(fuzz(500, seed), aggregatePrograms(disjunction, convex = true, mixedTerms = true)) { p ->
                withClue(p.text) { answers(p.text) shouldBe p.oracle() }
            }
        }
        // With `!=`: an error when the aggregate is recursive and the bound is strictly inside its range.
        var rejected = 0
        val config = fuzz(500, 70)
        checkAll(config, aggregatePrograms(disjunction = true, convex = false, mixedTerms = true)) { p ->
            withClue(p.text) {
                either { Kasp.solve(p.text).map { it.toString() }.toSet() }.fold(
                    { e ->
                        rejected++
                        e.shouldBeInstanceOf<KaspError.GroundingError>().detail shouldContain "is not supported (it is not"
                    },
                    { it shouldBe p.oracle() },
                )
            }
        }
        (rejected in 1..config.iterations!! * 3 / 4) shouldBe true
    }

    test("non-convex aggregates agree with the oracle unless they are recursive, which is an error") {
        var rejected = 0
        val config = fuzz(400, 64)
        checkAll(config, aggregatePrograms(disjunction = true, convex = false)) { p ->
            withClue(p.text) {
                either { Kasp.solve(p.text).map { it.toString() }.toSet() }.fold(
                    { e ->
                        rejected++
                        e.shouldBeInstanceOf<KaspError.GroundingError>().detail shouldContain "is not supported (it is not"
                    },
                    { it shouldBe p.oracle() },
                )
            }
        }
        // Most programs are accepted: the error is for positive recursion through a non-convex aggregate.
        (rejected in 1..config.iterations!! * 3 / 4) shouldBe true
    }

    test("with one predicate for all atoms, aggregates are recursive only in the ground rules whose head they depend on") {
        // a(0), ..., a(4) instead of a0, ..., a4: every aggregate is recursive at the level of
        // predicates, so only the ground dependencies tell recursive aggregates (encoded, or an error
        // if they are not convex) from ordinary ones (any comparison and weights).
        fun unary(text: String) = text.replace(Regex("\\ba(\\d)"), "a($1)")
        var rejected = 0
        val config = fuzz(500, 65)
        checkAll(config, aggregatePrograms(disjunction = true, convex = false)) { p ->
            val text = unary(p.text)
            withClue(text) {
                either { Kasp.solve(text).map { it.toString() }.toSet() }.fold(
                    { e ->
                        rejected++
                        e.shouldBeInstanceOf<KaspError.GroundingError>().detail shouldContain "is not supported (it is not"
                    },
                    { it shouldBe p.oracle().mapTo(HashSet(), ::unary) },
                )
            }
        }
        (rejected in 1..config.iterations!! * 4 / 5) shouldBe true
    }

    test("a loop through a recursive aggregate may close through a rule whose aggregates are not positive in the loop (issue #24)") {
        // The rule that closes each loop has an aggregate over the loop's atoms that is not encoded
        // (negated, or over them negatively only); its positive body still depends on the loop. The
        // loops are unfounded, so the aggregate that starts them must be encoded. Expected answer
        // sets: Ferraris' semantics, as clingo computes them.
        val programs = mapOf(
            // As found by the re-seeded oracle specs, and reduced.
            "a1 :- a1. a2 :- not a1, #sum{3,e0:a0} >= 2. a2 | a1 :- a0, not #sum{2,e1:a0; 3,e0:not a2; 2,e1:not a0; 2,e1:a0} > 2. " +
                "a1 | a0 :- not a1, not #sum{2,e2:a1; 2,e0:a0; 2,e2:a0,a1} >= 0. a0 :- a2, not #max{3,e0:not a1} <= 0. a0 :- a1." to setOf(""),
            "a2 :- #sum{3,e0:a0} >= 2. a1 :- not #sum{2,e2:a0} >= 0. a0 :- a2, not #max{3,e0:not a1} <= 0." to setOf(""),
            "a0 | a3 :- a1. a1 :- a0, #count{-1,e0:a2; -1,e2:not a0} >= 0. a3 | a4 :- a4, not a0. {a2}. {a0} :- a2, #sum{3,e0:a1; 2,e2:a1} != 0." to
                setOf("", "a2"),
            "a1 :- a0, #count{-1,e2:not a0} >= 0. {a0} :- #sum{2,e2:a1} != 0." to setOf(""),
            // The same with other aggregates closing the loop.
            "p :- #count{x:q} >= 1. q :- p, #count{y:not p} < 1." to setOf(""),
            "p :- #count{x:q} >= 1. q :- p, not #count{y:q} > 1." to setOf(""),
            "{p} :- #count{x:q} > 0. q :- p, #count{y:not p} >= 0." to setOf(""),
            "d(1..2). p(X) :- d(X), #count{Y : q(Y), Y = X} >= 1. q(X) :- p(X), not #count{Y : q(Y)} > 5." to setOf("d(1) d(2)"),
            "d(1..2). {p(X)} :- d(X), #sum{2,Y : q(Y), Y = X} != 0. q(X) :- p(X), #count{Y : d(Y), not p(Y)} >= 0." to setOf("d(1) d(2)"),
            "d(1..3). r(X) :- d(X), #max{Y : s(Y), Y <= X} >= X. s(X) :- r(X), not #count{Y : s(Y)} >= 9. s(1)." to setOf("d(1) d(2) d(3) r(1) s(1)"),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
    }

    test("a rule whose head has atoms of several components keeps the encoding of its recursive aggregate (issue #32)") {
        // The rules of a (or r) and q were grounded again with the component of q, whose graph has b only
        // as a leaf, so that the aggregate was taken as not recursive and a supported itself through it.
        // Expected answer sets: clingo 5.6.2's.
        val programs = mapOf(
            // As reported.
            "a | q :- #count{ 1 : b } = 1. b :- a. s :- b, #count{ 1 : s } >= 1. q :- s." to setOf(""),
            "{ r(Y) : d(Y); r(1) } :- #min{ Z : d(Z), r(Z) } <= 2. d(1..3). r(Y) | q(Y) :- Y = #count{ Z : r(Z), Z > 1 }. " +
                "{ s(V) : r(V); q(Z) } :- Z = #sum{ X+1 : s(X) }, Z < 3." to setOf("d(1) d(2) d(3) q(0)", "d(1) d(2) d(3) r(0)"),
            // A choice without conditions is grounded whole too.
            "{ a; q } :- #count{ 1 : b } = 1. b :- a. s :- b, #count{ 1 : s } >= 1. q :- s." to setOf(""),
            // The loop has external support through c.
            "a | q :- #count{ 1 : b } = 1. b :- a. b :- c. { c }. s :- b, #count{ 1 : s } >= 1. q :- s." to setOf("", "a b c", "b c q"),
            // Head atoms of three components, and two of one (not head-cycle-free).
            "a | q | t :- #max{ 2 : b; 1 : c } >= 1. b :- a. c :- b. s :- c, #sum{ 1 : s } > 0. q :- s. r :- q, #count{ 1 : r } >= 1. t :- r." to
                setOf(""),
            "a | c | q :- #min{ 1 : b } <= 1. b :- a, c. a :- c. c :- a. s :- b, #count{ 1 : s } >= 1. q :- s. { b }." to
                setOf("", "a b c", "b q"),
            // Recursive in some instances only.
            "d(1..2). a(X) | q(X) :- d(X), #count{ Y : b(Y), Y >= X } >= 1. b(X) :- a(X). s(X) :- b(X), #count{ Y : s(Y) } >= 1. " +
                "q(X) :- s(X). { b(2) }." to setOf(
                "d(1) d(2)", "a(1) a(2) b(1) b(2) d(1) d(2)", "a(1) b(1) b(2) d(1) d(2) q(2)",
                "a(2) b(2) d(1) d(2) q(1)", "b(2) d(1) d(2) q(1) q(2)",
            ),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
        // The rule is in the ground program once, encoded.
        kasp { Kasp.ground(programs.keys.first()) }.lines().count { it.startsWith("a | q") } shouldBe 1
    }

    test("random programs with recursive aggregates in several components, shared by their rules, agree with the oracle (issue #32)") {
        for ((seed, tuning) in listOf(68L to SatTuning.DEFAULT, 69L to NO_GLUE)) {
            checkAll(fuzz(1000, seed), layeredPrograms()) { p ->
                withClue(p.text) { tunedAnswers(p.text, tuning) shouldBe p.oracle() }
            }
        }
    }

    test("the elements of a negated aggregate are not positive dependencies, so they make no aggregate recursive") {
        // With `b` depending positively on `a`, the #sum with a negative weight would be recursive (an error).
        answers("b :- not #count{e:a} > 0. a :- #sum{1,x:b; -1,y:c} >= 0. {c}.") shouldBe setOf("a")
    }

    test("the condition of a choice element in a probed rule is a positive dependency of the element's atom (review of #24)") {
        // q needs s (its condition) and s needs q (through the #count): the loop is unfounded, so the
        // #count must be encoded. The choice rule is deferred (its body aggregate is over q), and
        // probing it records q but not its condition s. Expected answer sets: clingo's.
        answers("{q:s} :- #count{x:q} >= 0. s :- #count{x:q} > 0.") shouldBe setOf("")
        answers("{q(2):s} :- 4 > #min{Y:q(Y)}. q(1). s :- #min{3,e1:q(2)} <= 3.") shouldBe setOf("q(1)")
    }

    test("a choice element's condition is a positive dependency in every shape of the loop (review of #24)") {
        // Expected answer sets: clingo 5.6.2's.
        val programs = mapOf(
            // The rules in the other order: the condition's atom is derived before the choice rule is probed.
            "s :- #count{x:q} > 0. {q:s} :- #count{x:q} >= 0." to setOf(""),
            // Not ground.
            "d(1..2). {q(X):s(X)} :- d(X), #count{Y:q(Y)} >= 0. s(X) :- d(X), #count{Y:q(Y), Y = X} > 0." to setOf("d(1) d(2)"),
            // The choice rule's own aggregate is negated: the rule is emitted, not probed.
            "{q:s} :- not #count{x:q} > 5. s :- #count{x:q} > 0." to setOf(""),
            // The loop closes through a disjunctive head.
            "{q:s} :- #count{x:q} >= 0. s | t :- #count{x:q} > 0." to setOf(""),
            // Through two elements of one choice: r needs q (its condition), q needs s, s needs r.
            "{q:s; r:q} :- #count{x:q;y:r} >= 0. s :- #sum{1,x:r} > 0." to setOf(""),
            // A negative literal in the condition: no dependency, the positive one still is.
            "{q:s,not t} :- #count{x:q} >= 0. s :- #count{x:q} > 0. {t}." to setOf("", "t"),
            // Found by the random programs below (reduced): each element's condition is the other's
            // atom, and a0 also needs a1 through the #sum; the choice rule's aggregate is negated.
            "{a0 : a1, not a0; a1 : a0} :- not #sum{0,e0 : a0} > 1. a0 :- #sum{1,e0 : a1} >= 1." to setOf(""),
            // The loop has external support through u.
            "{q:s} :- #count{x:q} >= 0. s :- #count{x:q} > 0. s :- u. {u}." to setOf("", "s u", "q s u"),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
    }

    test("random programs with conditional choice elements and recursive aggregates agree with the oracle (review of #24, #25)") {
        // A choice element whose condition is derived after its rule was first instantiated is
        // instantiated again (issue #25), also when all atoms are of one predicate, so in one component.
        fun unary(text: String) = text.replace(Regex("\\ba(\\d)"), "a($1)")
        for ((seed, oneAtom) in listOf(66L to false, 67L to true)) {
            checkAll(fuzz(400, seed), aggregatePrograms(disjunction = true, convex = true, conditionalChoices = true)) { p ->
                val text = if (oneAtom) unary(p.text) else p.text
                val oracle = p.oracle().let { o -> if (oneAtom) o.mapTo(HashSet(), ::unary) else o }
                withClue(text) { answers(text) shouldBe oracle }
            }
        }
    }

    test("a choice element whose condition is derived later in the same component is kept (found reviewing #24; also on v0.3.0)") {
        // The choice rule has no body, so it is instantiated once, before q is derived (q :- r puts
        // q in r's component); its element was dropped and never instantiated again (issue #25).
        answers("{r:q}. q :- r. q :- t. t.") shouldBe setOf("q t", "q r t")
        answers("1 {r:q}. q :- not #count{y:r} >= 0. q.") shouldBe setOf("q r")
    }

    test("a variable bound outside an aggregate compared with = keeps its value in the elements (found reviewing #24; also on main)") {
        // X is global (dom(X) binds it), so for X = 2 the elements are a:q(2) and b:q(2), both false,
        // and the count is 0. kasp grounds the elements of X = 1 into X = 2 as well (a and b,
        // unconditional), counts 2 and derives p(2). Not recursive: no #24 or #25. Expected: clingo's.
        answers("p(X) :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). dom(1..2).") shouldBe setOf("dom(1) dom(2) q(1)")
        answers("p(X) :- dom(X), #count{a : q(X); b : q(X)} = X. q(1). dom(1..2).") shouldBe setOf("dom(1) dom(2) q(1)")
        // Recursive, from the oracle comparison: answer set {q(1), r} is missing.
        answers("q(X) :- dom(X), r, #sum{Y : q(Y); 1,k : q(X)} = X. dom(1..2). q(1). {r}.") shouldBe
            setOf("dom(1) dom(2) q(1)", "dom(1) dom(2) q(1) r")
    }

    test("choice elements whose conditions are derived after the rule was first instantiated (issue #25)") {
        // Expected answer sets: clingo 5.6.2's.
        val programs = mapOf(
            // From the issue: the condition is a fact, also derived in the component; with a bound the program was UNSAT.
            "{s(Z) : r(Z)}. r(1). r(1) :- s(Y), a." to setOf("r(1)", "r(1) s(1)"),
            "1 {s(Z) : r(Z)}. r(1). r(1) :- s(Y), a." to setOf("r(1) s(1)"),
            // The element of a0 was dropped, then the rule was instantiated again with a0 taken as false.
            "{a1; a0 : a2, not a0; a2} :- not a0." to setOf("", "a1", "a2", "a1 a2"),
            // Recursion through the condition, one new condition atom in each round.
            "d(1..3). s(1). { q(X) : s(X) } :- d(X). s(X+1) :- q(X), d(X+1)." to setOf(
                "d(1) d(2) d(3) s(1)", "d(1) d(2) d(3) q(1) s(1) s(2)", "d(1) d(2) d(3) q(1) q(2) s(1) s(2) s(3)",
                "d(1) d(2) d(3) q(1) q(2) q(3) s(1) s(2) s(3)",
            ),
            // With bounds: the elements count once their conditions are derived.
            "d(1..3). q(1). 1 { r(X) : q(X) } 1. q(X+1) :- r(X), d(X+1)." to setOf("d(1) d(2) d(3) q(1) q(2) r(1)"),
            // A condition of several literals, one of them negative.
            "d(1..3). t(1). { p(X) : t(X), d(X), not u(X) }. t(X+1) :- p(X), d(X+1). u(3) :- p(2)." to setOf(
                "d(1) d(2) d(3) t(1)", "d(1) d(2) d(3) p(1) t(1) t(2)", "d(1) d(2) d(3) p(1) p(2) t(1) t(2) t(3) u(3)",
            ),
            // The elements of one rule in different components: r before q, q before p.
            "d(1..2). { p(X) : q(X); r(X) : d(X) } :- d(X). q(X) :- r(X)." to setOf(
                "d(1) d(2)", "d(1) d(2) q(1) r(1)", "d(1) d(2) q(2) r(2)", "d(1) d(2) q(1) q(2) r(1) r(2)",
                "d(1) d(2) p(1) q(1) r(1)", "d(1) d(2) p(2) q(2) r(2)", "d(1) d(2) p(1) q(1) q(2) r(1) r(2)",
                "d(1) d(2) p(2) q(1) q(2) r(1) r(2)", "d(1) d(2) p(1) p(2) q(1) q(2) r(1) r(2)",
            ),
            // Each element's condition is derived from the other element's atom.
            "{ a : b; c : a }. b :- c. b :- e. { e }." to setOf("", "b e", "a b e", "a b c e"),
            // A rule with a recursive aggregate, its condition derived backwards one atom in each round.
            "d(1..5). s(5). { q(X) : s(X) } :- d(X), #count{ Y : q(Y) } >= 0. s(X-1) :- q(X), d(X), X > 1." to setOf(
                "d(1) d(2) d(3) d(4) d(5) s(5)", "d(1) d(2) d(3) d(4) d(5) q(5) s(4) s(5)",
                "d(1) d(2) d(3) d(4) d(5) q(4) q(5) s(3) s(4) s(5)", "d(1) d(2) d(3) d(4) d(5) q(3) q(4) q(5) s(2) s(3) s(4) s(5)",
                "d(1) d(2) d(3) d(4) d(5) q(2) q(3) q(4) q(5) s(1) s(2) s(3) s(4) s(5)",
                "d(1) d(2) d(3) d(4) d(5) q(1) q(2) q(3) q(4) q(5) s(1) s(2) s(3) s(4) s(5)",
            ),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
    }

    test("choice elements with conditions beside aggregate assignments, global guards and solved arithmetic (issues #25, #26)") {
        // From a random comparison with clingo 5.6.2 (expected: its answer sets); main lost answer sets in each.
        val programs = mapOf(
            // A recursive #count assignment defines the condition of an element.
            "d(0..3). { p(3) : r(0) } :- r(X), b, a. p(X) :- X = #count{ A : s(A); A : q(A); A : s(A), not s(A) }, X <= 2. q(0). q(2). { s(Y) : p(Y) }." to setOf(
                "d(0) d(1) d(2) d(3) p(2) q(0) q(2)", "d(0) d(1) d(2) d(3) p(2) q(0) q(2) s(2)",
            ),
            // A recursive #min assignment in the body of the split elements, and an aggregate compared with a global variable.
            "d(0..3). { s(Y) : p(Y), not b; r(Y) : q(Y) } :- not b. b :- r(0). { p(Y) : r(Y), not r(Y); a : s(2) } :- X = #min{ A,t : p(A); A : r(A); 2 : not q(3) }, X <= 3, not r(X). { p(0) }. { a : a } :- d(X), #count{ A : s(A), not r(A), A != X; A : q(A) } <= X-1." to setOf(
                "d(0) d(1) d(2) d(3)", "d(0) d(1) d(2) d(3) p(0)", "d(0) d(1) d(2) d(3) p(0) s(0)",
            ),
            // A body solved for X (d(X-1)), and a #sum assignment.
            "{ r(X) : p(2); s(Y) : r(Y); s(X) : s(X), r(X) } :- d(X-1), X <= 3. q(X+1) :- s(X), d(X+1). { q(Y) : r(Y), p(Y); a : not b } :- X = #sum{ 2 }, X <= 3. d(0..3). r(1)." to setOf(
                "a d(0) d(1) d(2) d(3) q(2) r(1) s(1)", "a d(0) d(1) d(2) d(3) r(1)", "d(0) d(1) d(2) d(3) q(2) r(1) s(1)", "d(0) d(1) d(2) d(3) r(1)",
            ),
            // Recursion through a condition with arithmetic, and an equality solved for X (Y = X+1).
            "{ p(X) : p(X); q(X) : not a, s(X); r(X+1) : d(X+1), r(X) } :- d(X), #sum{ 2 } > X-1. { p(Y) : q(Y), s(Y); r(0) : a; b : s(1) }. p(X-1) :- s(X), d(X-1). { r(0) }. d(0..3). q(X) :- d(Y), Y = X+1, X <= 3, #max{ A : q(A); A : q(A); 1 : not r(X) } = 1." to setOf(
                "d(0) d(1) d(2) d(3) q(-1) r(0) r(1) r(2)", "d(0) d(1) d(2) d(3) q(-1) r(0) r(1) r(2) r(3)",
            ),
        )
        for ((text, expected) in programs) withClue(text) { answers(text) shouldBe expected }
    }

    test("a choice rule that is unsafe as written stays unsafe when its elements are grounded as rules of their own (issue #25)") {
        // X occurs in the body, so it is global, and the body does not bind it; {p(X)} :- not r(X), q(X). would be safe.
        either { Kasp.solve("{ p(X) : q(X) } :- not r(X). q(1).").toList() }.fold(
            { e -> e.shouldBeInstanceOf<KaspError.UnsafeRule>().message shouldContain "{p(X):q(X)} :- not r(X)." },
            { error("expected an unsafe rule, got $it") },
        )
    }

    // Metamorphic properties: they need no oracle, so they also cover programs too large to brute-force.
    val larger = programs(disjunction = true, choice = true, aggregates = true, atomCount = 6..12, maxRules = 20)

    test("the optimal answer sets do not depend on the solver's restart and deletion settings") {
        val weak = Arb.list(Arb.bind(Arb.int(0..11), Arb.int(1..3), Arb.int(1..2)) { k, w, l -> Triple(k, w, l) }, 1..4)
        checkAll(fuzz(150, 31), larger, weak) { p, ws ->
            val text = p.text + ws.joinToString("") { (k, w, l) -> "\n:~ a${k % p.atoms}. [$w@$l, $k]" }
            for (strategy in OptimizationStrategy.entries) {
                val all = SolveOptions(models = 0, optimizationStrategy = strategy)
                withClue("$strategy\n$text") { tunedAnswers(text, AGGRESSIVE, all) shouldBe answers(text, all) }
            }
        }
    }

    test("core-guided optimization and branch and bound find the same optimal answer sets on larger programs") {
        checkAll(fuzz(150, 32), larger, weakConstraints(10)) { p, ws ->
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
        checkAll(fuzz(100, 33), coveringPrograms(9..14), atomCosts(), weakConstraints(4)) { p, costs, ws ->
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
            checkAll(fuzz(200, seed), kind) { p ->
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
            checkAll(fuzz(150, 44), programs(disjunction = true, choice = true, aggregates = true, atomCount = 4..8, maxRules = 10)) { p ->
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
            checkAll(fuzz(200, 45), programs(disjunction = true, choice = true, aggregates = true, atomCount = 3..8, maxRules = 12)) { p ->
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
        checkAll(fuzz(150, 46), programs(disjunction = true, choice = true, aggregates = true, atomCount = 4..8, maxRules = 6), Arb.int(2..5)) { p, n ->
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
        checkAll(fuzz(150, 47), programs(disjunction = true, choice = true, aggregates = true), weakConstraints(6)) { p, ws ->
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
        checkAll(fuzz(150, 48), coveringPrograms(3..8), atomCosts(), weakConstraints(3)) { p, costs, ws ->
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
        checkAll(fuzz(100, 49), larger, weakConstraints(8)) { p, ws ->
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
        checkAll(fuzz(60, 50), coveringPrograms(9..14), atomCosts(), weakConstraints(4)) { p, costs, ws ->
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

internal enum class Kind { RULE, CHOICE, CONSTRAINT }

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

// ---------------------------------------------------------------------------------------------
// Aggregates in recursion: an oracle for Ferraris' semantics, which gringo/clingo implement.
// Written from the definitions, independently of the solver: a program is a propositional formula,
// an aggregate the conjunction of Ferraris' implications, and an answer set X a model of the
// formula with no proper subset that satisfies its reduct w.r.t. X.
// ---------------------------------------------------------------------------------------------

internal sealed interface PropFormula {
    data class Var(val atom: Int) : PropFormula
    data class And(val parts: List<PropFormula>) : PropFormula
    data class Or(val parts: List<PropFormula>) : PropFormula
    data class Implies(val premise: PropFormula, val conclusion: PropFormula) : PropFormula

    fun holds(m: Set<Int>): Boolean = when (this) {
        is Var -> atom in m
        is And -> parts.all { it.holds(m) }
        is Or -> parts.any { it.holds(m) }
        is Implies -> !premise.holds(m) || conclusion.holds(m)
    }

    /** Ferraris' reduct: every maximal subformula that [m] does not satisfy becomes false. */
    fun reduct(m: Set<Int>): PropFormula = if (!holds(m)) FALSE else when (this) {
        is Var -> this
        is And -> And(parts.map { it.reduct(m) })
        is Or -> Or(parts.map { it.reduct(m) })
        is Implies -> Implies(premise.reduct(m), conclusion.reduct(m))
    }

    companion object {
        val TRUE: PropFormula = And(emptyList())
        val FALSE: PropFormula = Or(emptyList())
        fun not(f: PropFormula): PropFormula = Implies(f, FALSE)
    }
}

/** A literal over atom `a<atom>`. */
private data class BodyLit(val atom: Int, val positive: Boolean) {
    fun formula(): PropFormula = if (positive) PropFormula.Var(atom) else PropFormula.not(PropFormula.Var(atom))
    override fun toString(): String = if (positive) "a$atom" else "not a$atom"
}

/** An aggregate element `w,e<id> : condition`; elements with the same id have the same tuple. */
private data class AggElement(val weight: Int, val id: Int, val condition: List<BodyLit>)

/** Ground terms of every type in ascending order, as clingo 5.6.2 (and ASP-Core-2) orders them. */
private val ASCENDING: List<String> = listOf("#inf", "-1", "2", "a", "b", "\"a\"", "\"b\"", "f(1)", "f(a)", "f(\"a\")", "g(0)", "f(0,0)", "#sup")

/** With [terms], a weight or bound `n` (of `#min` or `#max`) stands for `ASCENDING[n]`. */
private data class AggLiteral(
    val function: String,
    val elements: List<AggElement>,
    val op: String,
    val bound: Int,
    val negated: Boolean,
    val terms: Boolean = false,
) {
    private fun text(n: Int): String = if (terms) ASCENDING[n] else "$n"

    /** The place of a weight or bound in the order of terms, with `#inf` and `#sup` at its ends. */
    private fun rank(n: Int): Long = when {
        terms && n == 0 -> Long.MIN_VALUE
        terms && n == ASCENDING.lastIndex -> Long.MAX_VALUE
        else -> n.toLong()
    }

    /** Does the aggregate hold for the set of tuples `(weight, id)`? */
    fun holdsFor(tuples: Set<Pair<Int, Int>>): Boolean {
        val weights = tuples.map { it.first }
        val value: Long = when (function) {
            "#count" -> tuples.size.toLong()
            "#sum" -> weights.sumOf { it.toLong() }
            "#max" -> weights.maxOfOrNull(::rank) ?: Long.MIN_VALUE // #inf
            else -> weights.minOfOrNull(::rank) ?: Long.MAX_VALUE // #sup
        }
        val c = value.compareTo(rank(bound))
        return when (op) {
            "<" -> c < 0
            "<=" -> c <= 0
            "=" -> c == 0
            "!=" -> c != 0
            ">=" -> c >= 0
            else -> c > 0
        }
    }

    /**
     * Ferraris' formula: for every set of elements whose tuples do not satisfy the aggregate, if all
     * their conditions hold then the condition of another element holds.
     */
    fun formula(): PropFormula {
        val n = elements.size
        val conditions = elements.map { e -> PropFormula.And(e.condition.map { it.formula() }) }
        val parts = (0 until (1 shl n)).mapNotNull { mask ->
            val inside = (0 until n).filter { mask and (1 shl it) != 0 }
            if (holdsFor(inside.map { elements[it].weight to elements[it].id }.toSet())) return@mapNotNull null
            PropFormula.Implies(PropFormula.And(inside.map { conditions[it] }), PropFormula.Or((0 until n).filter { it !in inside }.map { conditions[it] }))
        }
        val f = PropFormula.And(parts)
        return if (negated) PropFormula.not(f) else f
    }

    override fun toString(): String =
        (if (negated) "not " else "") + "$function{ " +
            elements.joinToString("; ") { e -> "${text(e.weight)},e${e.id} : " + e.condition.joinToString(", ") } + " } $op ${text(bound)}"
}

/**
 * A rule; a choice rule's [head] has one atom per element, each with its condition in [conditions]
 * (none if [conditions] is empty).
 */
private data class AggRule(
    val kind: Kind,
    val head: List<Int>,
    val body: List<BodyLit>,
    val aggregate: AggLiteral?,
    val conditions: List<List<BodyLit>> = emptyList(),
) {
    private fun condition(i: Int): List<BodyLit> = conditions.getOrElse(i) { emptyList() }

    fun formula(): PropFormula {
        val body = PropFormula.And(body.map { it.formula() } + listOfNotNull(aggregate?.formula()))
        val head = when (kind) {
            Kind.RULE -> PropFormula.Or(head.map { PropFormula.Var(it) })
            // `{p : c}` is `c -> p | not p`, one implication per element.
            Kind.CHOICE -> PropFormula.And(
                head.mapIndexed { i, p ->
                    PropFormula.Implies(
                        PropFormula.And(condition(i).map { it.formula() }),
                        PropFormula.Or(listOf(PropFormula.Var(p), PropFormula.not(PropFormula.Var(p)))),
                    )
                },
            )
            Kind.CONSTRAINT -> PropFormula.FALSE
        }
        return PropFormula.Implies(body, head)
    }

    override fun toString(): String {
        val b = (body.map { it.toString() } + listOfNotNull(aggregate?.toString())).joinToString(", ")
        val h = when (kind) {
            Kind.RULE -> head.joinToString(" | ") { "a$it" }
            Kind.CHOICE -> head.indices.joinToString("; ", "{", "}") { i ->
                "a${head[i]}" + if (condition(i).isEmpty()) "" else " : " + condition(i).joinToString(", ")
            }
            Kind.CONSTRAINT -> ""
        }
        return when {
            b.isEmpty() -> "$h."
            h.isEmpty() -> ":- $b."
            else -> "$h :- $b."
        }
    }
}

private class AggProgram(val atoms: Int, val rules: List<AggRule>) {
    val text: String = rules.joinToString("\n")

    override fun toString(): String = text

    fun oracle(): Set<String> {
        val program = PropFormula.And(rules.map { it.formula() })
        val result = HashSet<String>()
        for (mask in 0 until (1 shl atoms)) {
            val m = (0 until atoms).filter { mask and (1 shl it) != 0 }.toSet()
            if (!program.holds(m)) continue
            val reduct = program.reduct(m)
            val elements = m.toList()
            val minimal = (0 until (1 shl elements.size) - 1).none { subMask ->
                reduct.holds(elements.filterIndexed { i, _ -> subMask and (1 shl i) != 0 }.toSet())
            }
            if (minimal) result += m.map { "a$it" }.sorted().joinToString(" ")
        }
        return result
    }
}

/**
 * Small programs whose rules have body aggregates over the same atoms they define, so aggregates
 * are often recursive: `#count`, `#sum`, `#min`, `#max` with one to four elements whose conditions
 * are one or two literals, and often several elements with the same tuple. [convex] keeps to
 * non-negative weights and comparisons other than `!=`. With [conditionalChoices], choice rules are
 * more frequent and have one to three elements, most with a condition of one or two literals. With
 * [mixedTerms], the aggregates are `#min` and `#max` over terms of every type ([ASCENDING]).
 */
private fun aggregatePrograms(
    disjunction: Boolean,
    convex: Boolean,
    atomCount: IntRange = 2..5,
    maxRules: Int = 7,
    conditionalChoices: Boolean = false,
    mixedTerms: Boolean = false,
): Arb<AggProgram> =
    arbitrary { rs ->
        val r: Random = rs.random
        val atoms = r.nextInt(atomCount.first, atomCount.last + 1)
        fun atom() = r.nextInt(atoms)
        fun lit(positive: Boolean = r.nextInt(100) < 80) = BodyLit(atom(), positive)
        fun aggregate(): AggLiteral {
            val function = (if (mixedTerms) listOf("#min", "#max") else listOf("#count", "#sum", "#sum", "#min", "#max")).random(r)
            fun term() = r.nextInt(ASCENDING.size)
            val elements = List(r.nextInt(1, 5)) {
                val condition = listOf(lit()) + if (r.nextInt(100) < 25) listOf(lit()) else emptyList()
                val weight = if (mixedTerms) term() else if (convex) r.nextInt(0, 4) else r.nextInt(-2, 4)
                AggElement(weight, r.nextInt(0, 3), condition.distinct())
            }
            // Elements with the same id share the tuple, so they must have the same weight.
            val shared = elements.map { e -> e.copy(weight = elements.first { it.id == e.id }.weight) }
            val ops = if (convex) listOf("<", "<=", "=", ">=", ">", ">=", ">") else listOf("<", "<=", "=", "!=", ">=", ">")
            val op = ops.random(r)
            // Often the weight of an element, where the operators differ.
            val bound = if (!mixedTerms) r.nextInt(0, 5) else if (r.nextBoolean()) shared.random(r).weight else term()
            return AggLiteral(function, shared, op, bound, negated = r.nextInt(100) < 15, terms = mixedTerms)
        }
        val rules = List(r.nextInt(1, maxRules + 1)) {
            val roll = r.nextInt(100)
            val kind = when {
                roll < (if (conditionalChoices) 35 else 15) -> Kind.CHOICE
                roll >= 90 -> Kind.CONSTRAINT
                else -> Kind.RULE
            }
            val head = when (kind) {
                Kind.RULE -> if (disjunction && r.nextInt(100) < 25) (0 until atoms).shuffled(r).take(2) else listOf(atom())
                Kind.CHOICE -> listOf(atom())
                Kind.CONSTRAINT -> emptyList()
            }
            val body = List(r.nextInt(0, 3)) { lit() }.distinct()
            val aggregate = if (r.nextInt(100) < 70 || (kind == Kind.CONSTRAINT && body.isEmpty())) aggregate() else null
            if (conditionalChoices && kind == Kind.CHOICE) {
                // One to three elements, most with a condition of one or two literals.
                val atomsOfHead = (0 until atoms).shuffled(r).take(r.nextInt(1, minOf(3, atoms) + 1))
                val conditions = atomsOfHead.map { if (r.nextInt(100) < 70) List(r.nextInt(1, 3)) { lit() }.distinct() else emptyList() }
                AggRule(kind, atomsOfHead, body, aggregate, conditions)
            } else {
                AggRule(kind, head, body, aggregate)
            }
        }
        AggProgram(atoms, rules)
    }

/**
 * Programs whose atoms are in two or three layers: a rule's body has atoms of the layer of one of its
 * head atoms, or of lower ones, and its other head atoms are often in higher layers, so that the head
 * has atoms of several components of the dependency graph. Most rules are positive, with an
 * aggregate that needs some of its elements, so that there are many loops through aggregates.
 */
private fun layeredPrograms(): Arb<AggProgram> = arbitrary { rs ->
    val r: Random = rs.random
    val layers = List(r.nextInt(2, 4)) { r.nextInt(1, 3) }.flatMapIndexed { layer, size -> List(size) { layer } }
    val atoms = layers.indices
    fun atom(layer: Int) = atoms.filter { if (r.nextInt(100) < 80) layers[it] == layer else layers[it] <= layer }.random(r)
    fun lit(layer: Int) = BodyLit(atom(layer), r.nextInt(100) < 93)
    fun aggregate(layer: Int): AggLiteral {
        val function = listOf("#count", "#count", "#sum", "#min", "#max").random(r)
        val weights = List(3) { r.nextInt(1, 4) }
        val elements = List(r.nextInt(1, 4)) {
            val id = r.nextInt(0, 3)
            AggElement(weights[id], id, List(if (r.nextInt(100) < 25) 2 else 1) { lit(layer) }.distinct())
        }
        val op = if (function == "#min") listOf("<", "<=", "=").random(r) else listOf(">", ">=", "=").random(r)
        return AggLiteral(function, elements, op, r.nextInt(1, 4), negated = false)
    }
    val rules = atoms.flatMap { a ->
        val layer = layers[a]
        List(r.nextInt(1, 3)) {
            val higher = atoms.filter { layers[it] > layer }
            val others = if (r.nextInt(100) < 60) higher.shuffled(r).take(r.nextInt(1, 3)) else emptyList()
            val aggregate = if (r.nextInt(100) < 70) aggregate(layer) else null
            val body = if (aggregate == null || r.nextInt(100) < 25) listOf(lit(layer)) else emptyList()
            AggRule(if (r.nextInt(100) < 25) Kind.CHOICE else Kind.RULE, (others + a).shuffled(r), body, aggregate)
        }
    }
    val start = if (r.nextInt(100) < 60) listOf(AggRule(Kind.CHOICE, listOf(atoms.random(r)), emptyList(), null)) else emptyList()
    AggProgram(layers.size, (rules + start).shuffled(r))
}

/** A term over X and its value for each value of X, `null` if undefined; `k` is a constant, on which arithmetic is undefined. */
private class PartialTerm(val text: String, val value: (String) -> String?)

private val PARTIAL_TERMS: List<PartialTerm> = run {
    fun arithmetic(text: String, f: (Int) -> Int?) = PartialTerm(text) { x -> x.toIntOrNull()?.let(f)?.toString() }
    listOf(
        PartialTerm("X") { it },
        PartialTerm("X/0") { null },
        PartialTerm("1/0") { null },
        PartialTerm("1") { "1" },
        PartialTerm("2") { "2" },
        arithmetic("X+1") { it + 1 },
        arithmetic("2/X") { if (it == 0) null else 2 / it },
        arithmetic("2/(X-1)") { if (it == 1) null else 2 / (it - 1) },
        arithmetic("X\\X") { if (it == 0) null else 0 },
        arithmetic("|X-1|") { kotlin.math.abs(it - 1) },
    )
}

/** A rule over X with the head and body atoms `a(t)`; for a choice, [op] and [bound] are the bound on its right. */
private class PartialRule(
    val kind: Kind,
    val head: List<PartialTerm>,
    val pos: List<PartialTerm>,
    val neg: List<PartialTerm>,
    val op: String,
    val bound: PartialTerm?,
) {
    override fun toString(): String {
        val atoms = head.map { "a(${it.text})" }
        val h = when (kind) {
            Kind.RULE -> atoms.joinToString(" | ")
            Kind.CHOICE -> "{${atoms.joinToString("; ")}}" + if (bound == null) "" else " $op ${bound.text}"
            Kind.CONSTRAINT -> ""
        }
        return "$h :- ${(listOf("d(X)") + pos.map { "a(${it.text})" } + neg.map { "not a(${it.text})" }).joinToString(", ")}."
    }

    /**
     * The ground rules of the instance for [x], by the definition: an undefined term drops its choice
     * element, or, anywhere else, the instance. [atom] numbers the atom of a value.
     */
    fun instance(x: String, atom: (String) -> Int): List<GenRule> {
        fun atoms(terms: List<PartialTerm>) = terms.mapNotNull { it.value(x) }.map(atom).distinct()
        if ((pos + neg + listOfNotNull(bound) + if (kind == Kind.CHOICE) emptyList() else head).any { it.value(x) == null }) return emptyList()
        val heads = atoms(head)
        if (kind != Kind.CHOICE) return listOf(GenRule(kind, heads, atoms(pos), atoms(neg), null))
        // A constant is greater than every number of atoms.
        val violated = bound?.value?.invoke(x)?.let { b ->
            when (op) {
                ">=" -> b.toIntOrNull()?.let { Count(heads, "<", it) } ?: Count(heads, ">=", 0)
                else -> b.toIntOrNull()?.let { Count(heads, ">=", it + 1) }
            }
        }
        return heads.map { GenRule(Kind.CHOICE, listOf(it), atoms(pos), atoms(neg), null) } +
            listOfNotNull(violated).map { GenRule(Kind.CONSTRAINT, emptyList(), atoms(pos), atoms(neg), it) }
    }
}

private class PartialProgram(domain: List<String>, rules: List<PartialRule>) {
    val text: String = (rules.map { it.toString() } + domain.map { "d($it)." } + "#show a/1.").joinToString("\n")
    private val atoms = LinkedHashMap<String, Int>()
    private val ground = rules.flatMap { r -> domain.flatMap { x -> r.instance(x) { v -> atoms.getOrPut(v) { atoms.size } } } }

    override fun toString(): String = text

    fun oracle(): Set<String> {
        val values = atoms.keys.toList()
        return GenProgram(atoms.size, ground).oracle().mapTo(HashSet()) { m ->
            m.split(' ').filter { it.isNotEmpty() }.map { "a(${values[it.drop(1).toInt()]})" }.sorted().joinToString(" ")
        }
    }
}

/** Small programs over X in 0..2 or a constant, with disjunctions, choices, bounds and bodies that are undefined for some X. */
private fun partialPrograms(): Arb<PartialProgram> = arbitrary { rs ->
    val r = rs.random
    fun terms(sizes: IntRange) = List(sizes.random(r)) { PARTIAL_TERMS.random(r) }
    fun rule(): PartialRule {
        val kind = when (r.nextInt(10)) {
            in 0..4 -> Kind.RULE
            in 5..8 -> Kind.CHOICE
            else -> Kind.CONSTRAINT
        }
        val head = if (kind == Kind.CONSTRAINT) emptyList() else terms(1..3)
        val pos = terms(if (kind == Kind.CONSTRAINT) 1..2 else 0..1)
        val bound = if (kind == Kind.CHOICE && r.nextBoolean()) PARTIAL_TERMS.random(r) else null
        return PartialRule(kind, head, pos, terms(0..1), listOf("<=", ">=").random(r), bound)
    }
    PartialProgram(listOf("0", "1", "2", "k").shuffled(r).take(r.nextInt(1, 5)), List(r.nextInt(1, 5)) { rule() })
}
