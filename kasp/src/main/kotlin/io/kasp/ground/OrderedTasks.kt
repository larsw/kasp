package io.kasp.ground

import java.util.concurrent.CountDownLatch
import java.util.concurrent.LinkedBlockingQueue
import java.util.concurrent.atomic.AtomicInteger

/** Tasks handed out ahead of the one whose result is consumed, per thread: with a bound on each result, bounds the memory. */
private const val AHEAD_PER_THREAD = 4

private val POOL_IDS = AtomicInteger()

/**
 * Computes a numbered series of results on [threads] threads and consumes them in order on the
 * calling thread. The threads are daemon threads with a stack of [stackSize] bytes (0 for the JVM's
 * default), started when first needed; [close] ends them and returns when they have ended.
 */
internal class OrderedTasks(private val threads: Int, private val stackSize: Long = 0) : AutoCloseable {

    /** Tells the tasks of one [forEachInOrder] that their results are no longer wanted. */
    class Batch {
        @Volatile
        var stopped: Boolean = false
    }

    private val queue = LinkedBlockingQueue<Runnable>()
    private var workers: List<Thread> = emptyList()

    private fun start() {
        if (workers.isNotEmpty()) return
        val id = POOL_IDS.incrementAndGet()
        workers = List(threads) { n ->
            val loop = Runnable {
                while (true) {
                    val task = queue.take()
                    if (task === END) break
                    task.run()
                }
            }
            Thread(null, loop, "kasp-ground-$id-${n + 1}", stackSize).apply {
                isDaemon = true
                start()
            }
        }
    }

    /**
     * Calls [consume] with the result of [compute] for 0, 1, ..., [count] - 1, in this order and on the
     * calling thread, while [compute] runs ahead on the other threads (or on the calling thread, for a
     * result that is due and that no other thread has started). [compute] should end early, with any
     * result, once its batch is stopped. If [consume] returns `false`, no further result is consumed.
     *
     * Returns the number of results consumed. An exception of [compute] is thrown when its result is
     * due, as if everything ran in order. Whenever this returns or throws, no task of it runs any more.
     */
    fun <T> forEachInOrder(count: Int, compute: (Int, Batch) -> T, consume: (T) -> Boolean): Int {
        start()
        val batch = Batch()
        val ahead = ArrayDeque<Task<T>>()
        var next = 0
        var consumed = 0
        try {
            while (consumed < count) {
                while (next < count && ahead.size < AHEAD_PER_THREAD * threads) {
                    val task = Task(next++, batch, compute)
                    ahead += task
                    queue += task
                }
                val due = ahead.removeFirst()
                // If no other thread has started the task that is due, compute it here.
                due.run()
                val result = due.await()
                consumed++
                if (!consume(result)) break
            }
        } finally {
            batch.stopped = true
            for (task in ahead) task.cancel()
            for (task in ahead) task.awaitEnd()
        }
        return consumed
    }

    /** One task; it runs once, on whichever thread gets to it first, or never if cancelled before. */
    private class Task<T>(private val index: Int, private val batch: Batch, private val compute: (Int, Batch) -> T) : Runnable {
        private val state = AtomicInteger(NEW)
        private val ended = CountDownLatch(1)
        private var result: T? = null
        private var failure: Throwable? = null

        override fun run() {
            if (!state.compareAndSet(NEW, RUNNING)) return
            try {
                result = compute(index, batch)
            } catch (e: Throwable) {
                failure = e
            } finally {
                ended.countDown()
            }
        }

        fun cancel() {
            if (state.compareAndSet(NEW, CANCELLED)) ended.countDown()
        }

        /** Waits until the task has run or was cancelled, however often the thread is interrupted. */
        fun awaitEnd() {
            var interrupted = false
            while (true) {
                try {
                    ended.await()
                    break
                } catch (_: InterruptedException) {
                    interrupted = true
                }
            }
            // Grounding ignores interrupts, but keeps them for the caller.
            if (interrupted) Thread.currentThread().interrupt()
        }

        /** The result of the task, which has been started. */
        @Suppress("UNCHECKED_CAST")
        fun await(): T {
            awaitEnd()
            failure?.let { throw it }
            return result as T
        }

        private companion object {
            const val NEW = 0
            const val RUNNING = 1
            const val CANCELLED = 2
        }
    }

    override fun close() {
        repeat(workers.size) { queue += END }
        var interrupted = false
        for (worker in workers) {
            while (worker.isAlive) {
                try {
                    worker.join()
                } catch (_: InterruptedException) {
                    interrupted = true
                }
            }
        }
        workers = emptyList()
        if (interrupted) Thread.currentThread().interrupt()
    }

    private companion object {
        val END = Runnable {}
    }
}
