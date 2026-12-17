package io.kasp

import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import arrow.core.raise.either
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.ints.shouldBeLessThan
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.string.shouldNotContain
import io.kotest.property.Arb
import io.kotest.property.PropTestConfig
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.boolean
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.orNull
import io.kotest.property.checkAll
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy
import java.math.BigDecimal
import java.sql.Connection
import java.sql.PreparedStatement
import java.sql.ResultSet
import java.sql.SQLException
import java.util.logging.Handler
import java.util.logging.Level
import java.util.logging.LogRecord
import javax.sql.DataSource

/** What a [Recording] data source saw: the statements prepared and the rows read. */
private class Trace {
    val statements = ArrayList<String>()
    var rows = 0

    /** When set, getConnection fails once the metadata statement of a read was prepared twice. */
    var losingConnection = false

    fun reset() {
        statements.clear()
        rows = 0
    }

    fun connectionLost(): Boolean = losingConnection && statements.count { "WHERE 1 = 0" in it } >= 2
}

/** The records that the `io.kasp` logger (the target of System.getLogger("io.kasp")) published while [block] ran. */
private fun <T> logged(block: () -> T): Pair<T, List<LogRecord>> {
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

/**
 * Wraps a data source to record every prepared statement and count the rows read; statements
 * for which [failing] holds throw an SQLException, as a database would that rejects them.
 */
private fun recording(target: DataSource, trace: Trace, failing: (String) -> Boolean = { false }): DataSource =
    wrap(DataSource::class.java, target, trace, failing)

private fun <T : Any> wrap(iface: Class<T>, target: T, trace: Trace, failing: (String) -> Boolean): T = iface.cast(
    Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { _, method, args ->
        if (method.name == "getConnection" && trace.connectionLost()) throw SQLException("connection lost")
        if (method.name == "prepareStatement") {
            val sql = args[0] as String
            trace.statements += sql
            if (failing(sql)) throw SQLException("rejected: $sql")
        }
        val result = try {
            method.invoke(target, *args.orEmpty())
        } catch (e: InvocationTargetException) {
            throw e.targetException
        }
        if (method.name == "next" && result == true) trace.rows++
        @Suppress("UNCHECKED_CAST")
        when (val type = method.returnType) {
            Connection::class.java, PreparedStatement::class.java, ResultSet::class.java ->
                result?.let { wrap(type as Class<Any>, it, trace, failing) }
            else -> result
        }
    },
)

private data class EmpData(val dept: String?, val salary: Int?, val active: Boolean?, val amount: BigDecimal?)

/** Departments, including strings that read as symbols, integers, `null` and `true`. */
private val departments = Arb.of("sales", "Sales", "42", "007", "x y", "null", "hr", "true", "-3").orNull(0.15)

private val rows: Arb<List<EmpData>> = Arb.list(
    arbitrary {
        EmpData(
            departments.bind(),
            Arb.int(-3..12).orNull(0.15).bind(),
            Arb.boolean().orNull(0.2).bind(),
            Arb.of(BigDecimal("3"), BigDecimal("3.50"), BigDecimal("7.00"), BigDecimal("-1")).orNull(0.2).bind(),
        )
    },
    0..25,
)

/** Constants that rules compare the arguments with: all kinds of terms, also ones no row gives. */
private val deptConstants = listOf("sales", "\"Sales\"", "42", "\"007\"", "\"x y\"", "null", "hr", "true", "-3", "\"sales\"", "f(1)")
private val numberConstants = listOf("-1", "0", "3", "5", "7", "12", "null", "sales", "\"7\"")

/** One body condition on the variables D (dept), S (salary), F (active) and A (amount) of `emp(X, D, S, F, A)`. */
private val conditions: Arb<String> = arbitrary {
    val ops = listOf("=", "!=", "<", "<=", ">", ">=")
    when (Arb.int(0..4).bind()) {
        0 -> "D = ${Arb.of(deptConstants).bind()}"
        1 -> "S ${Arb.of(ops).bind()} ${Arb.of(numberConstants).bind()}"
        2 -> "F = ${Arb.of("true", "false", "null").bind()}"
        3 -> "A ${Arb.of("=", "<", ">").bind()} ${Arb.of(numberConstants + "\"3.50\"").bind()}"
        else -> "${Arb.of(numberConstants).bind()} ${Arb.of(ops).bind()} S"
    }
}

/** A body use of `emp/5`: positive with some conditions, or (rarely) a use that blocks the push-down. */
private val uses: Arb<String> = arbitrary {
    when (Arb.int(0..21).bind()) {
        0 -> "p(X) :- q(X), not emp(X, sales, 1, true, 3). q(1..3)."
        1 -> "p(N) :- N = #count{ X : emp(X, _, _, _, _) }."
        2 -> "p(X) :- emp(X, _, _, _, _)."
        3 -> "-emp(1, hr, 2, true, 3) :- q(1). q(1)."
        else -> {
            val conds = Arb.list(conditions, 0..3).bind()
            val constant = Arb.of("D", "D", "D", Arb.of(deptConstants).bind()).bind()
            "p(X) :- " + (listOf("emp(X, $constant, S, F, A)") + conds).joinToString(", ") + "."
        }
    }
}

private val programs: Arb<String> = arbitrary {
    val body = Arb.list(uses, 1..3).bind().joinToString("\n")
    val choice = if (Arb.boolean().bind()) "{ c(X) : emp(X, D, S, F, A), S > 4 } 1.\n" else ""
    val show = Arb.of("#show p/1. #show c/1.", "#show p/1. #show c/1.", "#show p/1. #show c/1.", "").bind()
    "$show\n$choice$body"
}

/**
 * Differential tests for the SQL push-down: the answer sets must be the same with and without
 * it, and with it, fewer rows are read when the rules are selective.
 */
internal class JdbcPushDownSpec : FunSpec({

    val db: DataSource = jdbcDataSource("jdbc:h2:mem:kasp_pushdown;DB_CLOSE_DELAY=-1")
    val trace = Trace()
    val recorded = recording(db, trace)

    fun sql(vararg statements: String) {
        db.connection.use { c -> c.createStatement().use { st -> statements.forEach { st.execute(it) } } }
    }

    fun load(data: List<EmpData>) {
        sql("DELETE FROM Emp")
        db.connection.use { c ->
            c.prepareStatement("INSERT INTO Emp VALUES (?, ?, ?, ?, ?)").use { st ->
                data.forEachIndexed { i, r ->
                    st.setInt(1, i)
                    st.setObject(2, r.dept)
                    st.setObject(3, r.salary)
                    st.setObject(4, r.active)
                    st.setObject(5, r.amount)
                    st.addBatch()
                }
                st.executeBatch()
            }
        }
    }

    fun answers(module: AspModule, pushDown: Boolean): Set<String> {
        module.pushDown = pushDown
        return kasp { module.solve().map { it.toString() }.toSet() }
    }

    beforeSpec {
        sql("CREATE TABLE Emp (id INT, dept VARCHAR(20), salary INT, active BOOLEAN, amount DECIMAL(10, 2))")
    }

    test("the answer sets are the same with and without push-down") {
        var pushed = 0
        checkAll(300, PropTestConfig(seed = 19), rows, programs, Arb.boolean()) { data, program, query ->
            load(data)
            val module = aspModule {
                if (query) {
                    fromQuery(recorded, "SELECT id, dept, salary, active, amount FROM Emp WHERE id >= ?", "emp", 0)
                } else {
                    fromTable(recorded, "Emp")
                }
                +program
            }
            val plain = answers(module, pushDown = false)
            trace.reset()
            val narrowed = answers(module, pushDown = true)
            if (trace.statements.any { "WHERE (" in it || "WHERE 1 = 0" in it }) pushed++
            withClue("rows $data\nprogram:\n$program\nstatements ${trace.statements}") {
                narrowed shouldBe plain
            }
        }
        withClue("programs whose reads were narrowed") { pushed shouldBeGreaterThan 100 }
    }

    test("a selective rule reads only the rows it can use") {
        load(List(200) { i -> EmpData(if (i % 10 == 0) "sales" else "hr", i, i % 2 == 0, null) })
        val module = aspModule {
            fromTable(recorded, "Emp")
            +"#show rich/1. rich(X) :- emp(X, sales, S, _, _), S > 100."
        }
        trace.reset()
        val plain = answers(module, pushDown = false)
        trace.rows shouldBe 200
        trace.reset()
        answers(module, pushDown = true) shouldBe plain
        plain.single().split(" ") shouldHaveSize 9
        trace.statements.last() shouldBe "SELECT * FROM Emp WHERE (\"DEPT\" = ? AND (\"SALARY\" > ? OR \"SALARY\" IS NULL))"
        trace.rows shouldBe 9
    }

    test("relations that are shown, or switched off per source, are read whole") {
        load(List(20) { i -> EmpData("hr", i, true, null) })
        val shown = aspModule {
            fromTable(recorded, "Emp")
            +"rich(X) :- emp(X, sales, S, _, _), S > 100."
        }
        answers(shown, pushDown = true)
        trace.statements.last() shouldNotContain "WHERE"
        trace.reset()
        val off = aspModule {
            fromTable(recorded, "Emp", pushDown = false)
            +"#show rich/1. rich(X) :- emp(X, sales, S, _, _), S > 100."
        }
        answers(off, pushDown = true)
        trace.statements.last() shouldBe "SELECT * FROM Emp"
        trace.rows shouldBe 20
    }

    test("a query is narrowed as a derived table, after its own parameters") {
        load(List(20) { i -> EmpData(if (i < 5) "sales" else "hr", i, true, null) })
        trace.reset()
        val module = aspModule {
            fromQuery(recorded, "SELECT id AS who, dept AS team FROM Emp WHERE salary < ?", "member", 15)
            +"#show s/1. s(W) :- member(who: W, team: sales)."
        }
        answers(module, pushDown = true) shouldBe setOf("s(0) s(1) s(2) s(3) s(4)")
        trace.statements.last() shouldBe "SELECT * FROM (SELECT id AS who, dept AS team FROM Emp WHERE salary < ?) q WHERE (\"TEAM\" = ?)"
        trace.rows shouldBe 5
    }

    test("when the database rejects the narrowed statement, the relation is read whole") {
        load(List(10) { i -> EmpData("sales", i, true, null) })
        val rejecting = recording(db, trace) { "WHERE (" in it }
        val module = aspModule {
            fromTable(rejecting, "Emp")
            +"#show s/1. s(X) :- emp(X, sales, S, _, _), S < 3."
        }
        trace.reset()
        val (result, records) = logged { answers(module, pushDown = true) }
        result shouldBe setOf("s(0) s(1) s(2)")
        trace.statements.last() shouldBe "SELECT * FROM Emp"
        trace.statements.any { "WHERE (" in it } shouldBe true
        // The fallback is not silent: one warning per read, with the database's message.
        records shouldHaveSize 1
        records.single().level shouldBe Level.WARNING
        records.single().message shouldContain "rejected: SELECT * FROM Emp WHERE ("
        records.single().message shouldContain "reading the whole relation instead"
    }

    test("with the module switch off, a read needs no metadata query for the narrowing") {
        load(List(5) { i -> EmpData("sales", i, true, null) })
        val module = aspModule {
            fromTable(recorded, "Emp")
            +"#show s/1. s(X) :- emp(X, sales, S, _, _), S < 3."
        }
        trace.reset()
        kasp { module.solve().toList() }
        // One "WHERE 1 = 0" statement for the columns of the schema, none for the narrowing.
        trace.statements.count { "WHERE 1 = 0" in it } shouldBe 1
        trace.statements.last() shouldBe "SELECT * FROM Emp"
    }

    test("a lost connection is raised, not mistaken for a rejected narrowed statement") {
        load(List(10) { i -> EmpData("sales", i, true, null) })
        val module = aspModule {
            fromTable(recording(db, trace), "Emp")
            +"#show s/1. s(X) :- emp(X, sales, S, _, _), S < 3."
            pushDown = true
        }
        trace.reset()
        trace.losingConnection = true
        val (result, records) = try {
            logged { either { module.solve().toList() } }
        } finally {
            trace.losingConnection = false
        }
        result.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        trace.statements.none { "WHERE (" in it } shouldBe true
        records shouldHaveSize 0
    }

    test("classical negation of the relation keeps every row, for its consistency constraint") {
        load(listOf(EmpData("hr", 2, true, BigDecimal("3")), EmpData("sales", 5, true, null)))
        val module = aspModule {
            fromTable(recorded, "Emp")
            +"#show p/1. p(X) :- emp(X, sales, S, _, _). -emp(0, hr, 2, true, 3)."
        }
        answers(module, pushDown = false) shouldBe emptySet()
        answers(module, pushDown = true) shouldBe emptySet()
    }

    test("a relation that no rule uses is not read") {
        load(List(10) { i -> EmpData("sales", i, true, null) })
        val module = aspModule {
            fromTable(recorded, "Emp")
            +"#show p/0. p."
        }
        trace.reset()
        answers(module, pushDown = true) shouldBe setOf("p")
        trace.statements.last() shouldContain "WHERE 1 = 0"
        trace.rows shouldBeLessThan 1
    }
})
