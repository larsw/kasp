package io.kasp

import io.kasp.solve.SatSolver
import io.kasp.solve.negLit
import io.kasp.solve.posLit
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

class NormalizeSpec : FunSpec({
    val solver = SatSolver()
    val a = solver.newVar()
    val b = solver.newVar()
    val c = solver.newVar()

    test("sorts and removes duplicates without touching the input") {
        val input = intArrayOf(posLit(c), negLit(a), posLit(c), posLit(b), negLit(a))
        val copy = input.copyOf()
        solver.normalize(input)!!.toList() shouldBe copy.distinct().sorted()
        input.toList() shouldBe copy.toList()
    }

    test("complementary literals make a tautology") {
        solver.normalize(intArrayOf(posLit(a), posLit(b), negLit(a))) shouldBe null
    }

    test("empty and singleton inputs") {
        solver.normalize(intArrayOf())!!.size shouldBe 0
        solver.normalize(intArrayOf(posLit(a), posLit(a)))!!.toList() shouldBe listOf(posLit(a))
    }
})
