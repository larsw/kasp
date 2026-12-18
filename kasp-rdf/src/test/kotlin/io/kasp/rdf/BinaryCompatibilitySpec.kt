package io.kasp.rdf

import io.kasp.AspModule
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import org.apache.jena.graph.Node

/** The JVM signatures of the 0.3.0 `fromSparql`, `fromGraph` and `toTerm` stay available (hidden from Kotlin source). */
internal class BinaryCompatibilitySpec : FunSpec({
    val rdf = Class.forName("io.kasp.rdf.RdfKt")

    fun has(name: String, vararg parameters: Class<*>): Boolean =
        runCatching { rdf.getMethod(name, *parameters) }.isSuccess

    test("fromSparql and fromGraph keep their 0.3.0 signatures, with and without default arguments") {
        val sparql = arrayOf(AspModule::class.java, RdfStore::class.java, String::class.java, String::class.java, Map::class.java)
        has("fromSparql", *sparql) shouldBe true
        has("fromSparql\$default", *sparql, Int::class.java, Any::class.java) shouldBe true
        val graph = arrayOf(AspModule::class.java, RdfStore::class.java, String::class.java, String::class.java)
        has("fromGraph", *graph) shouldBe true
        has("fromGraph\$default", *graph, Int::class.java, Any::class.java) shouldBe true
    }

    test("toTerm keeps its 0.3.0 signature next to the overload with a literal mapping") {
        has("toTerm", Node::class.java) shouldBe true
        has("toTerm", Node::class.java, LiteralMapping::class.java) shouldBe true
    }
})
