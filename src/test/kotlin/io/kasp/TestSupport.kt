package io.kasp

/** All answer sets of [program], each rendered as a sorted, space-separated string. */
internal fun answers(program: String, options: SolveOptions = SolveOptions()): Set<String> =
    kasp { Kasp.solve(program, options).map { it.toString() }.toSet() }

/** Number of answer sets of [program]. */
internal fun count(program: String): Int = kasp { Kasp.solve(program).count() }
