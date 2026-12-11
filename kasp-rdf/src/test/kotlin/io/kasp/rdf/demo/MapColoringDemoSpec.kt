package io.kasp.rdf.demo

import io.kasp.kasp
import io.kasp.rdf.Fuseki
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

internal class MapColoringDemoSpec : FunSpec({

    test("the demo colors South America with one yellow country and stores the coloring in Fuseki") {
        Fuseki(Fuseki.resource("south-america.ttl")).use { fuseki ->
            val answer = kasp { colorMap(fuseki.store) }
            answer.cost.single().value shouldBe 1

            val coloring = storedColoring(fuseki.url)
            coloring.size shouldBe 13
            coloring.values.count { it == "yellow" } shouldBe 1
            fuseki.ask(
                """
                PREFIX geo: <$GEO>
                ASK { ?a geo:borders ?b GRAPH <$COLORING> { ?a geo:color ?k . ?b geo:color ?k } }
                """,
            ) shouldBe false
        }
    }
})
