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

    test("SolveOptions keeps its 0.3.0 constructors and copy, which ground on as many threads as they solve on") {
        val options = SolveOptions::class.java
        val fields = arrayOf(Int::class.java, Optimization::class.java, Map::class.java, SolveMonitor::class.java, OptimizationStrategy::class.java, Int::class.java)
        val marker = Class.forName("kotlin.jvm.internal.DefaultConstructorMarker")
        val constructed = options.getConstructor(*fields)
            .newInstance(0, Optimization.OPTIMAL, emptyMap<String, Any>(), null, OptimizationStrategy.CORE_GUIDED, 4)
        constructed shouldBe SolveOptions(threads = 4)
        // Only threads given: the mask has every other bit set.
        options.getConstructor(*fields, Int::class.java, marker)
            .newInstance(0, null, null, null, null, 4, 0b011111, null) shouldBe SolveOptions(threads = 4)
        val copied = options.getMethod("copy", *fields)
            .invoke(SolveOptions(groundingThreads = 2), 1, Optimization.IGNORE, emptyMap<String, Any>(), null, OptimizationStrategy.BRANCH_AND_BOUND, 3)
        copied shouldBe SolveOptions(1, Optimization.IGNORE, emptyMap(), null, OptimizationStrategy.BRANCH_AND_BOUND, 3, groundingThreads = 2)
        options.getMethod("copy\$default", options, *fields, Int::class.java, Any::class.java)
            .invoke(null, SolveOptions(models = 5), 0, null, null, null, null, 2, 0b011111, null) shouldBe SolveOptions(models = 5, threads = 2)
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
