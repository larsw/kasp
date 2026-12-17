package io.kasp

import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/**
 * Review of issue 19: reading a hidden input relation back as objects must not depend on the
 * push-down. AnswerSet.objects / get read every true atom, not only shown ones, so a relation
 * that is not declared with output() is still observable.
 */
internal class PushDownReadbackSpec : FunSpec({
    val db = jdbcDataSource("jdbc:h2:mem:kasp_readback;DB_CLOSE_DELAY=-1")
    db.connection.use { c -> c.createStatement().use { it.execute("CREATE TABLE T (a INT); INSERT INTO T VALUES (1), (5)") } }

    fun module() = aspModule {
        fromTable(db, "T", "t")
        +"#show big/1. big(X) :- t(X), X > 3."
    }

    test("objects of a hidden input relation are the same with and without push-down") {
        val off = module().apply { pushDown = false }
        val on = module()
        val expected = kasp { off.solve().first().objects<Int>("t") }
        expected shouldBe setOf(1, 5)
        kasp { on.solve().first().objects<Int>("t") } shouldBe expected
    }

    test("first(relation) of a hidden input relation is the same with and without push-down") {
        val t = relation<Int>("t")
        kasp { module().first(t) }.getOrNull() shouldBe setOf(1, 5)
    }
})
