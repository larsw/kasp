package io.kasp

import io.kotest.assertions.arrow.core.shouldBeRight

/** All answer sets of [program], each rendered as a sorted, space-separated string. */
internal fun answers(program: String, options: SolveOptions = SolveOptions()): Set<String> =
    Kasp.solve(program, options).shouldBeRight().map { it.toString() }.toSet()

/** Number of answer sets of [program]. */
internal fun count(program: String): Int = Kasp.solve(program).shouldBeRight().count()
