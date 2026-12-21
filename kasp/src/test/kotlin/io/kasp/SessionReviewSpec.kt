package io.kasp

import io.kasp.syntax.Atom
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe

/** Defects found in the review of stage 1 of multi-shot solving (#17); these tests fail on d4bafdd. */
internal class SessionReviewSpec : FunSpec({

    test("an addition made while a source of another one is read is not lost") {
        val session = kasp { Kasp.session("a.") }
        // The inner `add` returns normally, so what it added must hold from then on (or it must be refused).
        val refused = runCatching {
            kasp {
                session.add {
                    source("p") {
                        session.add("q.")
                        listOf(Atom("p"))
                    }
                }
            }
        }.isFailure
        if (!refused) kasp { session.solve() }.single().toString() shouldBe "a p q"
    }
})
