package io.kasp

import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * Review of issue 19: AnswerSet.objects / get / first read every true atom, not only shown
 * ones, so a relation that is not declared with output() is still observable. The push-down is
 * opt-in because it changes what such a read-back sees.
 */
internal class PushDownReadbackSpec : FunSpec({
    val db = jdbcDataSource("jdbc:h2:mem:kasp_readback;DB_CLOSE_DELAY=-1")
    db.connection.use { c -> c.createStatement().use { it.execute("CREATE TABLE T (a INT); INSERT INTO T VALUES (1), (5)") } }

    fun module() = aspModule {
        fromTable(db, "T", "t")
        +"#show big/1. big(X) :- t(X), X > 3."
    }

    test("by default the whole table is read, so a hidden input relation reads back whole") {
        kasp { module().solve().first().objects<Int>("t") } shouldBe setOf(1, 5)
    }

    test("by default first(relation) of a hidden input relation is the whole table") {
        kasp { module().first(relation<Int>("t")) }.getOrNull() shouldBe setOf(1, 5)
    }

    test("with push-down on, a hidden input relation reads back only the rows that were read") {
        // Documented behaviour of pushDown = true: t is hidden by #show and not an output(), so
        // only the rows the rule can use (a > 3) are read. Declare output<Int>("t") to read it whole.
        val on = module().apply { pushDown = true }
        kasp { on.solve().first().objects<Int>("t") } shouldBe setOf(5)
        kasp { on.solve().first().toString() } shouldBe kasp { module().solve().first().toString() }
    }

    test("with push-down on, a hidden relation joined with another reads back only the rows with a partner") {
        // Issue 22: the semi-join narrows the read like a selection does, with the same remedy.
        fun joined() = aspModule {
            fromTable(db, "T", "t")
            input("wanted", listOf(5, 7))
            +"#show hit/1. hit(X) :- t(X), wanted(X)."
        }
        val on = joined().apply { pushDown = true }
        kasp { on.solve().first().objects<Int>("t") } shouldBe setOf(5)
        kasp { on.solve().first().toString() } shouldBe kasp { joined().solve().first().toString() }
        val declared = joined().apply {
            pushDown = true
            output<Int>("t")
        }
        kasp { declared.solve().first().objects<Int>("t") } shouldBe setOf(1, 5)
    }

    test("with push-down on, an output() relation is still read whole") {
        val on = module().apply {
            pushDown = true
            output<Int>("t")
        }
        kasp { on.solve().first().objects<Int>("t") } shouldBe setOf(1, 5)
    }
})
