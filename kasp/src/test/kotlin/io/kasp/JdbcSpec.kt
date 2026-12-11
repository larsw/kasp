package io.kasp

import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kasp.jdbc.toTable
import arrow.core.raise.either
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.types.shouldBeSameInstanceAs
import java.io.PrintWriter
import java.io.StringWriter
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Proxy
import java.sql.Connection
import java.sql.PreparedStatement
import java.sql.ResultSet
import java.sql.SQLException
import java.sql.SQLFeatureNotSupportedException
import java.sql.Statement
import java.time.LocalDate
import javax.sql.DataSource

internal data class Absence(val person: String, val day: LocalDate)

/**
 * Wraps a JDBC object so that `ResultSet.getObject(column, Class)` is unsupported, as in drivers
 * written before JDBC 4.1. Connections, statements and result sets it returns are wrapped as well.
 */
private fun <T : Any> withoutTypedGetObject(iface: Class<T>, target: T): T = iface.cast(
    Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { _, method, args ->
        if (method.name == "getObject" && args?.size == 2 && args[1] is Class<*>) {
            throw SQLFeatureNotSupportedException("getObject(int, Class)")
        }
        val result = try {
            method.invoke(target, *args.orEmpty())
        } catch (e: InvocationTargetException) {
            throw e.targetException
        }
        @Suppress("UNCHECKED_CAST")
        when (val type = method.returnType) {
            Connection::class.java, Statement::class.java, PreparedStatement::class.java, ResultSet::class.java ->
                result?.let { withoutTypedGetObject(type as Class<Any>, it) }
            else -> result
        }
    },
)

internal class JdbcSpec : FunSpec({

    val db: DataSource = jdbcDataSource("jdbc:h2:mem:kasp;DB_CLOSE_DELAY=-1")

    fun sql(vararg statements: String) {
        db.connection.use { c -> c.createStatement().use { st -> statements.forEach { st.execute(it) } } }
    }

    fun query(sql: String): List<List<Any?>> = db.connection.use { c ->
        c.createStatement().use { st ->
            st.executeQuery(sql).use { rs ->
                buildList { while (rs.next()) add((1..rs.metaData.columnCount).map { rs.getObject(it) }) }
            }
        }
    }

    beforeSpec {
        sql(
            "CREATE TABLE Connect (source VARCHAR(40), target VARCHAR(40))",
            """INSERT INTO Connect VALUES ('Rome','Milan'), ('Milan','Zurich'), ('Zurich','Oslo'),
                                          ('Oslo','Bergen'), ('Paris','Rome'), ('Lisbon','Madrid')""",
            "CREATE TABLE Reached (city VARCHAR(40))",
            "CREATE TABLE Calendar (employee INT, on_day DATE, absent BOOLEAN, week_hours INT)",
            """INSERT INTO Calendar VALUES (1, DATE '2026-12-14', TRUE, 0), (2, DATE '2026-12-14', FALSE, 30),
                                           (3, DATE '2026-12-15', TRUE, 12), (4, DATE '2026-12-14', FALSE, NULL)""",
        )
    }

    test("fromTable=Connect@db::arc — cities reachable from Rome") {
        val module = aspModule {
            fromTable(db, "Connect", "arc")
            +"""
                reachable(X,Y) :- arc(X,Y).
                reachable(X,Y) :- arc(X,U), reachable(U,Y).
                reaches(Y) :- reachable("Rome",Y).
            """
        }
        val reaches = module.output<String>("reaches")
        kasp { module.first(reaches) } shouldBeSome setOf("Milan", "Zurich", "Oslo", "Bergen")
    }

    test("table columns give the predicate a schema for named notation") {
        val module = aspModule {
            fromTable(db, "Calendar")
            +"""
                absent(E, D) :- calendar(employee: E, on_day: D, absent: true).
                unknownHours(E) :- calendar(employee: E, week_hours: null).
            """
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("absent").map { it.toString() }.toSet() shouldBe
            setOf("absent(1,\"2026-12-14\")", "absent(3,\"2026-12-15\")")
        answer.atoms("unknownHours").map { it.toString() } shouldBe listOf("unknownHours(4)")
        kasp { answer.list(relation<Absence>("absent")) }.map { it.day }.toSet() shouldBe
            setOf(LocalDate.of(2026, 12, 14), LocalDate.of(2026, 12, 15))
    }

    test("fromQuery binds parameters and uses the column labels") {
        val module = aspModule {
            fromQuery(db, "SELECT employee AS who, week_hours AS hours FROM Calendar WHERE on_day = ?", "load", LocalDate.of(2026, 12, 14))
            // SQL NULL becomes the symbol `null`; in ASP's total term order symbols sort after all
            // integers, so `null > 20` holds and NULLs must be excluded explicitly.
            +"busy(W) :- load(who: W, hours: H), H > 20, H != null. unknown(W) :- load(who: W, hours: null)."
        }
        val answer = kasp { module.solve().single() }
        answer.atoms("load").size shouldBe 3
        answer.atoms("busy").map { it.toString() } shouldBe listOf("busy(2)")
        answer.atoms("unknown").map { it.toString() } shouldBe listOf("unknown(4)")
    }

    test("toTable writes the atoms of an answer set") {
        val module = aspModule {
            fromTable(db, "Connect", "arc")
            +"""
                reachable(X,Y) :- arc(X,Y).
                reachable(X,Y) :- arc(X,U), reachable(U,Y).
                reaches(Y) :- reachable("Paris",Y).
            """
        }
        kasp { module.solve().single().toTable(db, "reaches", "Reached") } shouldBe 5
        query("SELECT city FROM Reached ORDER BY city").map { it.single() } shouldBe
            listOf("Bergen", "Milan", "Oslo", "Rome", "Zurich")
    }

    test("toTable writes function terms as text, into the table named after the predicate by default") {
        sql("CREATE TABLE label (name VARCHAR(40))")
        kasp { Kasp.solve("label(f(1)). label(a).").single().toTable(db, "label") } shouldBe 2
        query("SELECT name FROM label ORDER BY name").map { it.single() } shouldBe listOf("a", "f(1)")
    }

    test("drivers without java.time support in getObject still give dates and times") {
        val old = withoutTypedGetObject(DataSource::class.java, db)
        val answer = kasp {
            aspModule { fromQuery(old, "SELECT DATE '2026-12-14', TIMESTAMP '2026-12-14 08:30:00', TIME '08:30:00'", "t") }.solve().single()
        }
        answer.atoms("t").single().toString() shouldBe "t(\"2026-12-14\",\"2026-12-14T08:30\",\"08:30\")"
    }

    test("jdbcDataSource behaves as a plain javax.sql.DataSource") {
        val url = "jdbc:h2:mem:kasp_ds;DB_CLOSE_DELAY=-1"
        val ds = jdbcDataSource(url, "sa", "")
        ds.toString() shouldBe "DataSource($url)"
        ds.connection.use { it.isValid(1) shouldBe true }
        ds.getConnection("sa", "").use { it.isValid(1) shouldBe true }
        ds.loginTimeout = 5
        ds.loginTimeout shouldBe 5
        val log = PrintWriter(StringWriter())
        ds.logWriter = log
        ds.logWriter shouldBeSameInstanceAs log
        shouldThrow<SQLFeatureNotSupportedException> { ds.parentLogger }
        ds.isWrapperFor(DataSource::class.java) shouldBe true
        ds.unwrap(DataSource::class.java) shouldBeSameInstanceAs ds
        ds.isWrapperFor(Connection::class.java) shouldBe false
        shouldThrow<SQLException> { ds.unwrap(Connection::class.java) }
    }

    test("database errors are reported as values") {
        either { aspModule { fromTable(db, "Missing", "m"); +"x :- m(_)." }.solve() }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        either { aspModule { fromTable(db, "Connect; DROP TABLE Connect", "arc") }.solve() }
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        query("SELECT COUNT(*) FROM Connect").single().single() shouldBe 6L
    }
})
