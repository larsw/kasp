package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.io.File
import java.util.concurrent.TimeUnit

/**
 * Tests from the third review of the #25 fix (b2b0811): the evaluations of the body aggregates of an
 * element split from a choice rule are memoized for the whole instantiation, keyed by the values of
 * their global variables. The memo keeps every grounded aggregate alive until the instantiation ends,
 * also for instances that a later body literal drops, which nothing else keeps.
 */
internal class Review25cSpec : FunSpec({

    /** Grounds [text] with the CLI in a JVM of its own with a heap of [heapMb] MB; the exit status, or null on timeout. */
    fun groundInOwnJvm(text: String, heapMb: Int, seconds: Long): Int? {
        val java = File(System.getProperty("java.home"), "bin/java").path
        val process = ProcessBuilder(
            java, "-Xmx${heapMb}m", "-XX:+UseSerialGC", "-cp", System.getProperty("java.class.path"),
            "io.kasp.cli.MainKt", "--ground",
        ).redirectOutput(ProcessBuilder.Redirect.DISCARD).redirectError(ProcessBuilder.Redirect.DISCARD).start()
        process.outputStream.bufferedWriter().use { it.write(text) }
        if (!process.waitFor(seconds, TimeUnit.SECONDS)) {
            process.destroyForcibly()
            return null
        }
        return process.exitValue()
    }

    test("the aggregate memo of a choice element does not keep the aggregates of dropped instances alive") {
        // The element p(X) : q(X) is split off as {p(X)} :- d(X), #count{..} >= 2, not blocked(X), q(X).
        // The #count (up to 200 elements over the choice atoms s(Z), so not decided) is grounded once per
        // X and memoized; not blocked(X), which comes after it, drops all instances but ten. Main (and
        // d4c22b5, before the memo) grounds this in about 1 s with 256 MB (170 MB peak RSS); b2b0811 runs
        // out of heap after 9 s (20,000 aggregates of ~150 elements kept). With -Xmx1g and d(1..30000):
        // main 1.4 s, b2b0811 OutOfMemoryError after 45 s.
        val text = "d(1..20000). {s(1..200)}. q(X) :- d(X). blocked(X) :- d(X), X > 10. " +
            "{ p(X) : q(X) } :- d(X), #count{ Z : s(Z), Z < X+150 } >= 2, not blocked(X)."
        groundInOwnJvm(text, heapMb = 256, seconds = 120) shouldBe 0
    }

    test("the aggregates of a choice element are right when their memo is full") {
        // The fix: the memo holds a bounded number of evaluations, plus the last of each aggregate. Here
        // the #count of the p element has 200 bindings of X with 100 to 300 elements each (s is a choice,
        // so they are kept), more than the memo holds, and the q element assigns N for 3,000 bindings of X.
        // r(1..3) are derived in one round, after p(_,0) or q(_,0): the plans for the new atoms match
        // r(Y) before the body, so the bindings of X come back for each new atom, and those that are not
        // memoized are evaluated again. The answer sets are clingo 5.6.2's (132; atoms counted below).
        val text = "d(1..200). e(1..3000). {s(1..300)}. :- s(Z), Z > 2. r(0). t(1..3). " +
            "r(T) :- t(T), p(_,0). r(T) :- t(T), q(_,0). " +
            "{ p(X,Y) : r(Y) } :- d(X), #count{ Z : s(Z), Z < X+100 } > 0. " +
            "{ q(X,Y) : r(Y) } :- e(X), N = #count{ Z : s(Z), Z < X+1, Z > X-3 }, N > 1. " +
            ":- p(X,Y), X > 1. :- q(X,Y), X+Y > 3."
        val found = answers(text).map { a -> a.split(' ').filter { it[0] in "pqs" }.sorted() }
        found.size shouldBe 132
        found.flatten().groupingBy { it }.eachCount() shouldBe mapOf(
            "s(1)" to 122, "s(2)" to 122, "p(1,0)" to 80, "p(1,1)" to 64, "p(1,2)" to 64, "p(1,3)" to 64,
            "q(2,0)" to 64, "q(3,0)" to 64, "q(2,1)" to 56,
        )
    }
})
