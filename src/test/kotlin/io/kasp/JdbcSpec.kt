package io.kasp

import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kasp.jdbc.toTable
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf
import java.time.LocalDate
import javax.sql.DataSource

internal data class Absence(val person: String, val day: LocalDate)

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
        module.first(reaches).shouldBeRight() shouldBe setOf("Milan", "Zurich", "Oslo", "Bergen")
    }

    test("table columns give the predicate a schema for named notation") {
        val module = aspModule {
            fromTable(db, "Calendar")
            +"""
                absent(E, D) :- calendar(employee: E, on_day: D, absent: true).
                unknownHours(E) :- calendar(employee: E, week_hours: null).
            """
        }
        val answer = module.solve().shouldBeRight().single()
        answer.atoms("absent").map { it.toString() }.toSet() shouldBe
            setOf("absent(1,\"2026-12-14\")", "absent(3,\"2026-12-15\")")
        answer.atoms("unknownHours").map { it.toString() } shouldBe listOf("unknownHours(4)")
        answer.list(relation<Absence>("absent")).shouldBeRight().map { it.day }.toSet() shouldBe
            setOf(LocalDate.of(2026, 12, 14), LocalDate.of(2026, 12, 15))
    }

    test("fromQuery binds parameters and uses the column labels") {
        val module = aspModule {
            fromQuery(db, "SELECT employee AS who, week_hours AS hours FROM Calendar WHERE on_day = ?", "load", LocalDate.of(2026, 12, 14))
            // SQL NULL becomes the symbol `null`; in ASP's total term order symbols sort after all
            // integers, so `null > 20` holds and NULLs must be excluded explicitly.
            +"busy(W) :- load(who: W, hours: H), H > 20, H != null. unknown(W) :- load(who: W, hours: null)."
        }
        val answer = module.solve().shouldBeRight().single()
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
        val answer = module.solve().shouldBeRight().single()
        answer.toTable(db, "reaches", "Reached").shouldBeRight() shouldBe 5
        query("SELECT city FROM Reached ORDER BY city").map { it.single() } shouldBe
            listOf("Bergen", "Milan", "Oslo", "Rome", "Zurich")
    }

    test("database errors are reported as values") {
        aspModule { fromTable(db, "Missing", "m"); +"x :- m(_)." }.solve()
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        aspModule { fromTable(db, "Connect; DROP TABLE Connect", "arc") }.solve()
            .shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        query("SELECT COUNT(*) FROM Connect").single().single() shouldBe 6L
    }
})
