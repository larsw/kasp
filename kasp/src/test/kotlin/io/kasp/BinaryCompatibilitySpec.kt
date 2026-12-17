package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import javax.sql.DataSource

/**
 * The JVM signatures of the 0.3.0 `from*` functions stay available (hidden from Kotlin source),
 * so that code compiled against 0.3.0 keeps linking (checked against every public
 * 0.3.0 member with `javap`).
 */
internal class BinaryCompatibilitySpec : FunSpec({
    val jdbc = Class.forName("io.kasp.jdbc.JdbcKt")

    fun has(name: String, vararg parameters: Class<*>): Boolean =
        runCatching { jdbc.getMethod(name, *parameters) }.isSuccess

    test("fromTable and fromQuery keep their 0.3.0 signatures, with and without default arguments") {
        val base = arrayOf(AspModule::class.java, DataSource::class.java, String::class.java)
        has("fromTable", *base, String::class.java) shouldBe true
        has("fromTable\$default", *base, String::class.java, Int::class.java, Any::class.java) shouldBe true
        has("fromQuery", *base, String::class.java, Array<Any?>::class.java) shouldBe true
    }
})
