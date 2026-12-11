package io.kasp.util

/** Growable list of primitive ints (avoids boxing in hot loops). */
internal class IntList(capacity: Int = 4) {
    private var data = IntArray(maxOf(capacity, 1))

    var size: Int = 0
        private set

    operator fun get(i: Int): Int = data[i]

    operator fun set(i: Int, v: Int) {
        data[i] = v
    }

    fun add(v: Int) {
        if (size == data.size) data = data.copyOf(size * 2)
        data[size++] = v
    }

    fun removeLast(): Int = data[--size]

    fun last(): Int = data[size - 1]

    fun shrinkTo(n: Int) {
        size = n
    }

    fun clear() {
        size = 0
    }

    fun isEmpty(): Boolean = size == 0

    fun toIntArray(): IntArray = data.copyOf(size)

    fun toList(): List<Int> = List(size) { data[it] }
}
