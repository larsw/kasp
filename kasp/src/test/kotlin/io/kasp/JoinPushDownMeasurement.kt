package io.kasp

import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy
import java.sql.Connection
import java.sql.PreparedStatement
import java.sql.ResultSet
import javax.sql.DataSource

/** Counts the rows read through a data source. */
private class RowCounter {
    var rows = 0L

    fun on(target: DataSource): DataSource = wrap(DataSource::class.java, target)

    private fun <T : Any> wrap(iface: Class<T>, target: T): T = iface.cast(
        Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { _, method, args ->
            val result = try {
                method.invoke(target, *args.orEmpty())
            } catch (e: InvocationTargetException) {
                throw e.targetException
            }
            if (method.name == "next" && result == true) rows++
            @Suppress("UNCHECKED_CAST")
            when (val type = method.returnType) {
                Connection::class.java, PreparedStatement::class.java, ResultSet::class.java -> result?.let { wrap(type as Class<Any>, it) }
                else -> result
            }
        },
    )
}

private enum class Mode { OFF, SELECTIONS, JOINS }

/**
 * Rows read and wall time of the join push-down on 100,000 rows of an in-memory H2 database,
 * with push-down off, with selections only (no semi-joins: limit 0), and with semi-joins. Not a
 * test: run with `mvn test -pl kasp -Dtest=JoinPushDownMeasurement -Dkasp.measure=true`.
 */
internal class JoinPushDownMeasurement : FunSpec({
    val enabled = System.getProperty("kasp.measure") == "true"

    test("join push-down on 100,000 rows").config(enabled = enabled) {
        val db = jdbcDataSource("jdbc:h2:mem:kasp_measure;DB_CLOSE_DELAY=-1")
        db.connection.use { c ->
            c.createStatement().use { st ->
                st.execute("CREATE TABLE Emp (id INT, dept INT, salary INT)")
                st.execute("CREATE TABLE Dept (id INT, name VARCHAR(20))")
                st.execute("CREATE TABLE Emp2 (id INT, boss INT)")
            }
            c.prepareStatement("INSERT INTO Emp VALUES (?, ?, ?)").use { st ->
                for (i in 0 until 100_000) {
                    st.setInt(1, i); st.setInt(2, i % 1000); st.setInt(3, i % 5000)
                    st.addBatch()
                }
                st.executeBatch()
            }
            c.prepareStatement("INSERT INTO Emp2 VALUES (?, ?)").use { st ->
                for (i in 0 until 100_000) {
                    st.setInt(1, i); st.setInt(2, (i * 7) % 100_000)
                    st.addBatch()
                }
                st.executeBatch()
            }
            c.prepareStatement("INSERT INTO Dept VALUES (?, ?)").use { st ->
                for (i in 0 until 1000) {
                    st.setInt(1, i); st.setString(2, if (i % 100 == 0) "sales" else "dept$i")
                    st.addBatch()
                }
                st.executeBatch()
            }
        }

        data class Case(val name: String, val program: String, val setup: AspModule.(DataSource) -> Unit)

        val cases = listOf(
            Case("star join, selective dimension", "#show m/1. m(X) :- emp(X, D, _), dept(D, sales).") {
                fromTable(it, "Emp"); fromTable(it, "Dept")
            },
            Case("join with 50 in-memory values", "#show m/1. m(X) :- emp(X, D, _), wanted(D).") {
                fromTable(it, "Emp"); input("wanted", (0 until 50).map { d -> d * 20 })
            },
            Case("join, dimension not filtered", "#show m/1. m(X) :- emp(X, D, _), dept(D, _).") {
                fromTable(it, "Emp"); fromTable(it, "Dept")
            },
            Case("two large tables, one filtered (200 values)", "#show m/1. m(X) :- emp2(X, B), emp(B, _, S), S < 10.") {
                fromTable(it, "Emp"); fromTable(it, "Emp2")
            },
            Case("two large tables, 40,000 values (over the limit)", "#show m/1. m(X) :- emp2(X, B), emp(B, _, S), S < 2000.") {
                fromTable(it, "Emp"); fromTable(it, "Emp2")
            },
        )

        for (case in cases) {
            val counter = RowCounter()
            val modules = Mode.entries.associateWith { mode ->
                aspModule {
                    case.setup(this, counter.on(db))
                    +case.program
                    pushDown = mode != Mode.OFF
                }.also { if (mode == Mode.SELECTIONS) it.joinValuesLimit = 0 }
            }
            // Round robin, so that warm-up and garbage collection hit every mode alike.
            val runs = (0 until 15).flatMap { run ->
                Mode.entries.map { mode ->
                    System.gc()
                    counter.rows = 0
                    val start = System.nanoTime()
                    val answer = kasp { modules.getValue(mode).solve().map { a -> a.toString().length }.toList() }
                    val total = System.nanoTime() - start
                    Triple(mode, run, Triple(total, counter.rows, answer))
                }
            }
            val results = Mode.entries.associateWith { mode ->
                val mine = runs.filter { it.first == mode && it.second >= 5 }.map { it.third }
                Triple(mine.map { it.first }.sorted()[mine.size / 2] / 1_000_000.0, mine.last().second, mine.last().third)
            }
            results.values.map { it.third }.distinct().size shouldBe 1
            println(
                "MEASURE ${case.name}: " + results.entries.joinToString("; ") { (mode, r) ->
                    "%s %,d rows %.1f ms".format(mode, r.second, r.first)
                },
            )
        }
    }
})
