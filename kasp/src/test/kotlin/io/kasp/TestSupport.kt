package io.kasp

import io.kasp.solve.RestartPolicy
import io.kasp.solve.SatTuning
import io.kasp.syntax.parseProgram
import io.kotest.common.ExperimentalKotest
import io.kotest.property.PropTestConfig

/** All answer sets of [program], each rendered as a sorted, space-separated string. */
internal fun answers(program: String, options: SolveOptions = SolveOptions()): Set<String> =
    kasp { Kasp.solve(program, options).map { it.toString() }.toSet() }

/** Number of answer sets of [program]. */
internal fun count(program: String): Int = kasp { Kasp.solve(program).count() }

/**
 * Solver settings that make restarts, learnt clause deletion and activity rescaling happen on
 * small inputs: a restart after every unit of the Luby sequence, deletion as soon as a learnt
 * clause outlives the trail, and rescaling at variable activity 4 and clause activity 1.
 */
internal val AGGRESSIVE: SatTuning =
    SatTuning(restartBase = 1, initialMaxLearnts = 1.0, varActivityLimit = 4.0, clauseActivityLimit = 1.0)

/** [AGGRESSIVE], and no glue clauses: every learnt clause that is not binary or locked may be deleted. */
internal val NO_GLUE: SatTuning = AGGRESSIVE.copy(glueLbd = 0)

/** [NO_GLUE] with Glucose's dynamic restarts instead of Luby restarts. */
internal val NO_GLUE_GLUCOSE: SatTuning = NO_GLUE.copy(restartPolicy = RestartPolicy.GLUCOSE)

/** Like [answers], with the SAT core running on [tuning]. */
internal fun tunedAnswers(program: String, tuning: SatTuning, options: SolveOptions = SolveOptions()): Set<String> =
    kasp {
        solvePipeline(parseProgram(program, options.constants), emptyList(), options, ObjectContext.EMPTY, tuning)
            .map { it.toString() }.toSet()
    }

/**
 * The answer sets of [program] under [Optimization.OPTIMAL] with [strategy], in the order found,
 * each with its cost per level (zero costs left out).
 */
internal fun optimalAnswers(
    program: String,
    strategy: OptimizationStrategy,
    models: Int,
    tuning: SatTuning = SatTuning.DEFAULT,
): List<Pair<String, Map<Long, Long>>> = kasp {
    val options = SolveOptions(models = models, optimizationStrategy = strategy)
    solvePipeline(parseProgram(program), emptyList(), options, ObjectContext.EMPTY, tuning)
        .map { a -> a.toString() to a.cost.filter { it.value != 0L }.associate { it.level to it.value } }
        .toList()
}

/**
 * The answer sets of [program] in the order found, duplicates included, with the SAT core running
 * on [tuning]; the sequence is closed afterwards, which ends the threads of a parallel run.
 */
internal fun answerList(program: String, options: SolveOptions, tuning: SatTuning = SatTuning.DEFAULT): List<String> = kasp {
    solvePipeline(parseProgram(program, options.constants), emptyList(), options, ObjectContext.EMPTY, tuning)
        .use { answers -> answers.map { it.toString() }.toList() }
}

/** Like [answerList], with each answer set's cost per level (zero costs left out). */
internal fun costedAnswerList(program: String, options: SolveOptions, tuning: SatTuning = SatTuning.DEFAULT): List<Pair<String, Map<Long, Long>>> = kasp {
    solvePipeline(parseProgram(program, options.constants), emptyList(), options, ObjectContext.EMPTY, tuning)
        .use { answers -> answers.map { a -> a.toString() to a.cost.filter { it.value != 0L }.associate { it.level to it.value } }.toList() }
}

/**
 * The configuration of a seeded property test: [iterations] cases from [seed]. Two system
 * properties re-seed and lengthen every such test without editing it: `kasp.fuzz.seedOffset` is
 * added to the seed and `kasp.fuzz.factor` multiplies the iterations, e.g.
 * `mvn verify -Dkasp.fuzz.seedOffset=7919 -Dkasp.fuzz.factor=3`.
 */
@OptIn(ExperimentalKotest::class)
internal fun fuzz(iterations: Int, seed: Long): PropTestConfig = PropTestConfig(
    iterations = iterations * (System.getProperty("kasp.fuzz.factor")?.toIntOrNull() ?: 1),
    seed = seed + (System.getProperty("kasp.fuzz.seedOffset")?.toLongOrNull() ?: 0L),
)
