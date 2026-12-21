package io.kasp

import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.io.File
import java.util.concurrent.TimeUnit

/** Defects found while reviewing the second fix for issue #34 (aab1a8e). */
internal class Review34bSpec : FunSpec({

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

    test("the instances of a choice that give one ground rule take the memory of one") {
        // 1,331,000 instances of the body, all with the ground rule `{a} :- a.` and the same bounds. main (f42949a)
        // keeps the one rule and grounds this in 2 s with 256 MB; aab1a8e keeps an OwnBodyInstance, with a rule of
        // its own, for each instance, and runs out of memory. With d(1..150) and 1 GB: main 4 s, aab1a8e
        // OutOfMemoryError after 175 s.
        val text = "#external a. [free] d(1..110). 1 {a} :- a, d(X), d(Y), d(Z)."
        groundInOwnJvm(text, heapMb = 256, seconds = 40) shouldBe 0
    }
})
