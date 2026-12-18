package io.kasp

import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy
import java.sql.Connection
import java.sql.PreparedStatement
import java.sql.ResultSet
import java.sql.SQLException
import java.util.logging.Handler
import java.util.logging.Level
import java.util.logging.LogRecord
import javax.sql.DataSource

/** The statements a data source prepared and the rows it read; statements for which [failing] holds are rejected. */
private class Reads(val failing: (String) -> Boolean = { false }) {
    val statements = ArrayList<String>()
    var rows = 0

    fun reset() {
        statements.clear()
        rows = 0
    }

    /** The data statements: not the metadata queries (`WHERE 1 = 0` for the columns). */
    val data: List<String> get() = statements.filterNot { it.endsWith("WHERE 1 = 0") }

    fun on(target: DataSource): DataSource = wrap(DataSource::class.java, target)

    private fun <T : Any> wrap(iface: Class<T>, target: T): T = iface.cast(
        Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { _, method, args ->
            if (method.name == "prepareStatement") {
                val sql = args[0] as String
                statements += sql
                if (failing(sql)) throw SQLException("rejected: $sql")
            }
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

private fun <T> warnings(block: () -> T): Pair<T, List<LogRecord>> {
    val logger = java.util.logging.Logger.getLogger("io.kasp")
    val records = ArrayList<LogRecord>()
    val handler = object : Handler() {
        override fun publish(record: LogRecord) {
            records += record
        }

        override fun flush() = Unit

        override fun close() = Unit
    }
    logger.addHandler(handler)
    return try {
        block() to records
    } finally {
        logger.removeHandler(handler)
    }
}

/** The join push-down on a database: the statements, the rows read, and the fallbacks. */
internal class JdbcJoinPushDownSpec : FunSpec({

    val db: DataSource = jdbcDataSource("jdbc:h2:mem:kasp_join_reads;DB_CLOSE_DELAY=-1")

    fun sql(vararg statements: String) {
        db.connection.use { c -> c.createStatement().use { st -> statements.forEach { st.execute(it) } } }
    }

    fun answers(module: AspModule, pushDown: Boolean): List<String> {
        module.pushDown = pushDown
        return kasp { module.solve().map { it.toString() }.toList() }
    }

    beforeSpec {
        sql(
            "CREATE TABLE Staff (id INT, dept INT, salary INT)",
            "CREATE TABLE Depts (id INT, name VARCHAR(20))",
            "INSERT INTO Depts VALUES (1, 'sales'), (2, 'hr'), (3, 'sales'), (4, 'it'), (NULL, 'sales')",
            "CREATE TABLE Codes (code VARCHAR(10), label VARCHAR(10))",
            "INSERT INTO Codes VALUES ('1', 'one'), ('01', 'zero one'), ('null', 'text null'), (NULL, 'sql null'), ('x', 'ex')",
            "CREATE TABLE Nums (n INT)",
            "INSERT INTO Nums VALUES (1), (NULL), (5)",
        )
        db.connection.use { c ->
            c.prepareStatement("INSERT INTO Staff VALUES (?, ?, ?)").use { st ->
                for (i in 0 until 200) {
                    st.setInt(1, i)
                    if (i % 50 == 0) st.setObject(2, null) else st.setInt(2, 1 + i % 10)
                    st.setInt(3, i * 10)
                    st.addBatch()
                }
                st.executeBatch()
            }
        }
    }

    test("a join of two tables in one database reads only the rows with a partner") {
        val reads = Reads()
        val module = aspModule {
            fromTable(reads.on(db), "Staff")
            fromTable(reads.on(db), "Depts")
            +"#show member/1. member(X) :- staff(X, D, _), depts(D, sales)."
        }
        val plain = answers(module, pushDown = false)
        reads.rows shouldBe 205
        reads.reset()
        answers(module, pushDown = true) shouldBe plain
        // Depts has a constant and is read first; Staff gets its ids, NULL included (ASP's null equals null).
        reads.data shouldBe listOf(
            "SELECT * FROM Depts WHERE (\"NAME\" = ?)",
            "SELECT * FROM Staff WHERE ((\"DEPT\" IN (?, ?) OR \"DEPT\" IS NULL))",
        )
        // 16 staff in department 1, 20 in department 3, and 4 with NULL, which joins the NULL id.
        reads.rows shouldBe 3 + 40
        plain.single().split(" ") shouldHaveSize 40
    }

    test("terms decide the join, not SQL: '1' is 1, '01' is not, and 'null' and NULL are both null") {
        val reads = Reads()
        val module = aspModule {
            // Neither has a constant: the first added is read first, and the other gets its values.
            fromQuery(reads.on(db), "SELECT n FROM Nums WHERE n IS NULL OR n < ?", "nums", 5)
            fromTable(reads.on(db), "Codes")
            +"#show matched/1. matched(L) :- codes(C, L), nums(C)."
        }
        val plain = answers(module, pushDown = false)
        plain shouldBe listOf("matched(\"sql null\") matched(\"text null\") matched(one)")
        reads.reset()
        answers(module, pushDown = true) shouldBe plain
        reads.data.last() shouldBe "SELECT * FROM Codes WHERE ((\"CODE\" IN (?) OR \"CODE\" IS NULL OR \"CODE\" = ?))"
        reads.rows shouldBe 2 + 3
    }

    test("in-memory relations join with a table: their values become bind parameters") {
        val reads = Reads()
        val module = aspModule {
            fromTable(reads.on(db), "Staff")
            input("bosses", listOf(7, 8))
            +"#show boss/2. boss(X, D) :- staff(X, D, _), bosses(D)."
        }
        val plain = answers(module, pushDown = false)
        reads.reset()
        answers(module, pushDown = true) shouldBe plain
        reads.data shouldBe listOf("SELECT * FROM Staff WHERE (\"DEPT\" IN (?, ?))")
        reads.rows shouldBe 40
    }

    test("when the database rejects the semi-join, the relation is read whole, with a warning") {
        val reads = Reads { " IN (" in it }
        val module = aspModule {
            fromTable(reads.on(db), "Staff")
            input("bosses", listOf(7, 8))
            +"#show boss/2. boss(X, D) :- staff(X, D, _), bosses(D)."
        }
        val plain = answers(module, pushDown = false)
        reads.reset()
        val (result, records) = warnings { answers(module, pushDown = true) }
        result shouldBe plain
        reads.data.last() shouldBe "SELECT * FROM Staff"
        records shouldHaveSize 1
        records.single().level shouldBe Level.WARNING
        records.single().message shouldContain "reading the whole relation instead"
    }

    test("joins over the limit of values, with derived relations, or with a source switched off are not pushed") {
        val reads = Reads()
        fun module(rules: String, limit: Int = 1000, depts: Boolean = true) = aspModule {
            fromTable(reads.on(db), "Staff")
            fromTable(reads.on(db), "Depts", pushDown = depts)
            +rules
        }.also { it.joinValuesLimit = limit }
        val join = "#show member/1. member(X) :- staff(X, D, _), depts(D, sales)."
        reads.reset()
        answers(module(join, limit = 2), pushDown = true) shouldBe answers(module(join), pushDown = false)
        reads.data.first { "Staff" in it } shouldBe "SELECT * FROM Staff"
        reads.reset()
        answers(module("$join depts(9, sales) :- staff(9, _, _)."), pushDown = true)
        reads.data.first { "Staff" in it } shouldBe "SELECT * FROM Staff"
        // Depts opts out: it is read whole, and Staff still gets the values Depts has.
        reads.reset()
        answers(module(join, depts = false), pushDown = true) shouldBe answers(module(join), pushDown = false)
        reads.data.filter { "Depts" in it && "Staff" !in it }.last() shouldBe "SELECT * FROM Depts"
        reads.data.first { "Staff" in it } shouldContain "\"DEPT\" IN (?, ?)"
    }
})
