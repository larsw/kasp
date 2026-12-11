package io.kasp

import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kasp.jdbc.toTable
import io.kasp.syntax.Term
import arrow.core.raise.either
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeRight
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.property.Arb
import io.kotest.property.arbitrary.Codepoint
import io.kotest.property.arbitrary.arbitrary
import io.kotest.property.arbitrary.bigDecimal
import io.kotest.property.arbitrary.choice
import io.kotest.property.arbitrary.filter
import io.kotest.property.arbitrary.filterNot
import io.kotest.property.arbitrary.int
import io.kotest.property.arbitrary.list
import io.kotest.property.arbitrary.localDate
import io.kotest.property.arbitrary.localDateTime
import io.kotest.property.arbitrary.localTime
import io.kotest.property.arbitrary.long
import io.kotest.property.arbitrary.map
import io.kotest.property.arbitrary.of
import io.kotest.property.arbitrary.orNull
import io.kotest.property.arbitrary.printableAscii
import io.kotest.property.arbitrary.string
import io.kotest.property.checkAll
import java.math.BigDecimal
import java.math.RoundingMode
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.ZoneId
import java.time.temporal.ChronoUnit
import javax.sql.DataSource

private data class Row(
    val text: String?,
    val number: Long?,
    val day: LocalDate?,
    val stamp: LocalDateTime?,
    val time: java.time.LocalTime?,
    val amount: BigDecimal?,
    val note: String?,
)

/** Text values; the string `null` is left out, as it reads as the `null` symbol (SQL NULL). */
private val texts: Arb<String> = Arb.choice(
    Arb.string(0..12, Codepoint.printableAscii()),
    Arb.of("rome", "42", "-7", "007", "", "Rome", "a b", "æøå"),
).filterNot { it == "null" }

/**
 * Local date-times, including some that fall into a daylight saving gap of the JVM's time zone:
 * such times do not exist as instants there, which trips up conversions through java.sql.Timestamp.
 */
private val dateTimes: Arb<LocalDateTime> = run {
    val gaps = ZoneId.systemDefault().rules.transitions
        .filter { it.isGap && it.dateTimeBefore.year in 1970..2100 }
        .map { it.dateTimeBefore.plus(it.duration.dividedBy(2)) }
    val random = Arb.localDateTime(1900, 2200).map { it.truncatedTo(ChronoUnit.MICROS) }
    if (gaps.isEmpty()) random else Arb.choice(random, Arb.of(gaps))
}

private val rows: Arb<Row> = arbitrary {
    Row(
        texts.orNull(0.2).bind(),
        Arb.long().orNull(0.2).bind(),
        Arb.localDate(LocalDate.of(1900, 1, 1), LocalDate.of(2200, 12, 31)).orNull(0.2).bind(),
        dateTimes.orNull(0.2).bind(),
        Arb.localTime().orNull(0.2).bind()?.truncatedTo(ChronoUnit.SECONDS),
        Arb.bigDecimal(BigDecimal("-1E12"), BigDecimal("1E12")).orNull(0.2).bind()?.setScale(4, RoundingMode.HALF_UP),
        texts.orNull(0.2).bind(),
    )
}

private const val COLUMNS = "(c_text VARCHAR(100), c_number BIGINT, c_day DATE, c_stamp TIMESTAMP, c_time TIME, c_amount DECIMAL(20,4), c_note CLOB)"

internal class JdbcPropertySpec : FunSpec({

    val db: DataSource = jdbcDataSource("jdbc:h2:mem:kasp_properties;DB_CLOSE_DELAY=-1")

    fun sql(vararg statements: String) {
        db.connection.use { c -> c.createStatement().use { st -> statements.forEach { st.execute(it) } } }
    }

    /** All rows of [table], each column read as text, so that values of every type compare alike. */
    fun table(table: String): Set<List<String?>> = db.connection.use { c ->
        c.createStatement().use { st ->
            st.executeQuery("SELECT * FROM $table").use { rs ->
                buildSet { while (rs.next()) add((1..rs.metaData.columnCount).map { rs.getString(it) }) }
            }
        }
    }

    fun insert(table: String, values: List<Row>) = db.connection.use { c ->
        c.prepareStatement("INSERT INTO $table VALUES (?, ?, ?, ?, ?, ?, ?)").use { st ->
            for (r in values) {
                listOf(r.text, r.number, r.day, r.stamp, r.time, r.amount, r.note).forEachIndexed { i, v -> st.setObject(i + 1, v) }
                st.executeUpdate()
            }
        }
    }

    beforeSpec {
        sql("CREATE TABLE Source $COLUMNS", "CREATE TABLE Target $COLUMNS", "CREATE TABLE Short (code VARCHAR(5) NOT NULL)")
    }

    test("rows survive the way from a table through facts and a rule into another table") {
        checkAll(150, Arb.list(rows, 0..6)) { input ->
            sql("DELETE FROM Source", "DELETE FROM Target")
            insert("Source", input)
            kasp {
                val answer = aspModule {
                    fromTable(db, "Source", "src")
                    rules("dst(A,B,C,D,E,F,G) :- src(A,B,C,D,E,F,G).")
                }.solve().single()
                answer.toTable(db, "dst", "Target") shouldBe table("Source").size
                withClue(answer) { table("Target") shouldBe table("Source") }
            }
        }
    }

    test("toTable writes all rows or none") {
        checkAll(200, Arb.list(Arb.string(0..8, Codepoint.printableAscii()).filter { it != "null" }, 1..6)) { codes ->
            sql("DELETE FROM Short")
            val facts = codes.joinToString(" ") { "code(${Term.quote(it)})." }
            val answer = kasp { Kasp.solve(facts).single() }
            val result = either { answer.toTable(db, "code", "Short") }
            if (codes.all { it.length <= 5 }) {
                result.shouldBeRight() shouldBe codes.toSet().size
                table("Short") shouldBe codes.map { listOf(it) }.toSet()
            } else {
                result.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
                table("Short") shouldBe emptySet()
            }
        }
    }

    test("a column list must match the arity of the predicate") {
        checkAll(100, Arb.int(1..4), Arb.int(1..5)) { arity, columns ->
            val args = (1..arity).joinToString(",")
            val answer = kasp { Kasp.solve("p($args).").single() }
            val result = either { answer.toTable(db, "p", "Short", (1..columns).map { "c$it" }) }
            if (columns != arity) {
                result.shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>().message shouldContain "toTable(Short)"
            }
        }
    }

    test("table and column names that are not SQL identifiers are rejected before reaching the database") {
        val nonIdentifiers = Arb.string(1..10, Codepoint.printableAscii()).filterNot { Regex("[A-Za-z_][A-Za-z0-9_$.]*").matches(it) }
        checkAll(200, nonIdentifiers) { name ->
            val answer = kasp { Kasp.solve("p(1).").single() }
            either { answer.toTable(db, "p", name) }.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>().message shouldContain "not a valid SQL identifier"
            either { answer.toTable(db, "p", "Short", listOf(name)) }.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
            either { aspModule { fromTable(db, name, "q") }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.DatabaseError>()
        }
    }

    test("a predicate used with several arities cannot be written to one table") {
        checkAll(50, Arb.int(1..3), Arb.int(1..3).filter { it != 1 }) { a, b ->
            val atoms = "p(${(1..a).joinToString(",")}). p(${(1..a + b - 1).joinToString(",")})."
            either { Kasp.solve(atoms).single().toTable(db, "p", "Short") }.shouldBeLeft()
                .shouldBeInstanceOf<KaspError.DatabaseError>().message shouldContain "several arities"
        }
    }
})

