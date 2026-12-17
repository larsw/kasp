package io.kasp.ground

import java.util.concurrent.ExecutionException
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import java.util.concurrent.FutureTask
import java.util.concurrent.atomic.AtomicInteger

/** Tasks handed out ahead of the one whose result is consumed, per thread: bounds the results in memory. */
private const val AHEAD_PER_THREAD = 4

private val POOL_IDS = AtomicInteger()

/**
 * Computes a numbered series of results on several threads and consumes them in order on the calling
 * thread, which computes too while the next result is not there. The [threads] - 1 other threads are
 * daemon threads, started when first needed; [close] ends them.
 */
internal class OrderedTasks(private val threads: Int) : AutoCloseable {
    private var pool: ExecutorService? = null

    private fun pool(): ExecutorService = pool ?: run {
        val id = POOL_IDS.incrementAndGet()
        val names = AtomicInteger()
        Executors.newFixedThreadPool(threads - 1) { task ->
            Thread(task, "kasp-ground-$id-${names.incrementAndGet()}").apply { isDaemon = true }
        }.also { pool = it }
    }

    /**
     * Calls [consume] with the result of [compute] for 0, 1, ..., [count] - 1, in this order and on the
     * calling thread, while [compute] runs ahead on any thread. An exception of [compute] is thrown
     * when its result is due, as if everything ran in order; no task is started after an exception.
     */
    fun <T> forEachInOrder(count: Int, compute: (Int) -> T, consume: (T) -> Unit) {
        val pool = pool()
        val ahead = ArrayDeque<FutureTask<T>>()
        var next = 0
        try {
            repeat(count) {
                while (next < count && ahead.size < AHEAD_PER_THREAD * threads) {
                    val i = next++
                    ahead += FutureTask { compute(i) }.also(pool::execute)
                }
                val due = ahead.removeFirst()
                // Running a task that another thread has started does nothing. While that thread
                // finishes the task that is due, help with those due last.
                due.run()
                var i = ahead.lastIndex
                while (!due.isDone && i >= 0) ahead[i--].run()
                consume(await(due))
            }
        } finally {
            ahead.forEach { it.cancel(false) }
        }
    }

    /** The result of [task], however often the thread is interrupted: grounding ignores interrupts. */
    private fun <T> await(task: FutureTask<T>): T {
        var interrupted = false
        try {
            while (true) {
                try {
                    return task.get()
                } catch (_: InterruptedException) {
                    interrupted = true
                } catch (e: ExecutionException) {
                    throw e.cause ?: e
                }
            }
        } finally {
            if (interrupted) Thread.currentThread().interrupt()
        }
    }

    override fun close() {
        pool?.shutdownNow()
    }
}
