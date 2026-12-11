package io.kasp

import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan

class HashSpreadSpec : FunSpec({
    test("atoms over a grid of small integers have (almost) distinct hash codes") {
        val n = 300
        val hashes = HashSet<Int>()
        for (x in 0 until n) for (y in 0 until n) {
            hashes.add(Atom("path", listOf(Term.Num(x.toLong()), Term.Num(y.toLong()))).hashCode())
        }
        // 90,000 atoms; the unmixed List hash gave only ~600 distinct values.
        hashes.size shouldBeGreaterThan n * n * 99 / 100
    }
})
