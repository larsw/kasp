package io.kasp

import arrow.core.raise.Raise
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import javax.sql.DataSource

/**
 * The JVM signatures of 0.3.0 functions whose parameters changed stay available (hidden from
 * Kotlin source), so that code compiled against 0.3.0 keeps linking (checked against every public
 * 0.3.0 member with `javap`).
 */
internal class BinaryCompatibilitySpec : FunSpec({
    fun has(owner: Class<*>, name: String, vararg parameters: Class<*>): Boolean =
        runCatching { owner.getMethod(name, *parameters) }.isSuccess

    test("fromTable and fromQuery keep their 0.3.0 signatures, with and without default arguments") {
        val jdbc = Class.forName("io.kasp.jdbc.JdbcKt")
        val base = arrayOf(AspModule::class.java, DataSource::class.java, String::class.java)
        has(jdbc, "fromTable", *base, String::class.java) shouldBe true
        has(jdbc, "fromTable\$default", *base, String::class.java, Int::class.java, Any::class.java) shouldBe true
        has(jdbc, "fromQuery", *base, String::class.java, Array<Any?>::class.java) shouldBe true
    }

    test("Kasp.parse and parseProgram keep their 0.3.0 signatures (without includes), with and without default arguments") {
        val kasp = Kasp::class.java
        val parser = Class.forName("io.kasp.syntax.ParserKt")
        val text = arrayOf(Raise::class.java, String::class.java, Map::class.java)
        has(kasp, "parse", *text) shouldBe true
        has(kasp, "parse\$default", kasp, *text, Int::class.java, Any::class.java) shouldBe true
        has(parser, "parseProgram", *text) shouldBe true
        has(parser, "parseProgram\$default", *text, Int::class.java, Any::class.java) shouldBe true
    }

    test("the 0.3.0 signatures still parse") {
        val text = "p(n). #const n = 1."
        val viaKasp = kasp { Kasp::class.java.getMethod("parse", Raise::class.java, String::class.java, Map::class.java).invoke(Kasp, this, text, emptyMap<String, Any>()) }
        val viaParser = kasp {
            Class.forName("io.kasp.syntax.ParserKt").getMethod("parseProgram", Raise::class.java, String::class.java, Map::class.java)
                .invoke(null, this, text, emptyMap<String, Any>())
        }
        viaKasp.toString() shouldBe "p(1)."
        viaParser.toString() shouldBe "p(1)."
    }
})
