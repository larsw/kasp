package io.kasp

import io.kasp.solve.SatTuning
import io.kasp.syntax.parseProgram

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

/** Like [answers], with the SAT core running on [tuning]. */
internal fun tunedAnswers(program: String, tuning: SatTuning, options: SolveOptions = SolveOptions()): Set<String> =
    kasp {
        solvePipeline(parseProgram(program, options.constants), emptyList(), options, ObjectContext.EMPTY, tuning)
            .map { it.toString() }.toSet()
    }
