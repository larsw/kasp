package io.kasp.jdbc

import arrow.core.raise.Raise
import arrow.core.raise.context.ensure
import arrow.core.raise.context.raise
import arrow.core.raise.recover
import io.kasp.AnswerSet
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.mapping.Mapper
import io.kasp.mapping.NULL_TERM
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import java.io.PrintWriter
import java.math.BigDecimal
import java.sql.Clob
import java.sql.Connection
import java.sql.DriverManager
import java.sql.PreparedStatement
import java.sql.ResultSet
import java.sql.SQLException
import java.sql.SQLFeatureNotSupportedException
import java.sql.Time
import java.sql.Timestamp
import java.sql.Types
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.LocalTime
import java.util.logging.Logger
import javax.sql.DataSource

/*
 * Database access, after JASP's `fromTable=table@url::predicate` and `toTable` mappings.
 *
 * JASP delegates the evaluation to DLV-DB, which runs the logic program inside the DBMS; kasp
 * reads the rows into facts instead, so any JDBC source works. Tables are read each time the
 * module is solved, and their column names give the predicate a schema for named notation.
 */

private val IDENTIFIER = Regex("[A-Za-z_][A-Za-z0-9_$]*(\\.[A-Za-z_][A-Za-z0-9_$]*)*")

/**
 * Maps the rows of [table] to facts of [predicate] (JASP's `fromTable=table@db::predicate`).
 * Column names (lower-cased when the database reports them in upper case) become the columns
 * of the predicate for named notation.
 */
public fun AspModule.fromTable(dataSource: DataSource, table: String, predicate: String = table.lowercase()): AspModule {
    val sql = "SELECT * FROM $table"
    return lazySource(
        predicate,
        { checkIdentifier(table); columnsOf(dataSource, "$sql WHERE 1 = 0") },
        { checkIdentifier(table); rows(dataSource, sql, emptyList(), predicate, mapper) },
    )
}

/**
 * Maps the result of an SQL query to facts of [predicate]; [parameters] are bound to the `?`
 * placeholders. The query's column labels become the predicate's columns.
 */
public fun AspModule.fromQuery(dataSource: DataSource, sql: String, predicate: String, vararg parameters: Any?): AspModule {
    val params = parameters.toList()
    return lazySource(
        predicate,
        { columnsOf(dataSource, "SELECT * FROM ($sql) q WHERE 1 = 0", params) },
        { rows(dataSource, sql, params, predicate, mapper) },
    )
}

/**
 * Writes the atoms of [predicate] in this answer set as rows of [table] (JASP's `toTable`),
 * in a single transaction. [columns] optionally names the target columns, in argument order.
 * Returns the number of rows inserted.
 */
context(_: Raise<KaspError>)
public fun AnswerSet.toTable(
    dataSource: DataSource,
    predicate: String,
    table: String = predicate,
    columns: List<String>? = null,
): Int {
    checkIdentifier(table)
    columns?.forEach { checkIdentifier(it) }
    val atoms = atoms(predicate)
    if (atoms.isEmpty()) return 0
    val arity = atoms.first().args.size
    ensure(atoms.all { it.args.size == arity }) {
        KaspError.DatabaseError("predicate '$predicate' is used with several arities")
    }
    columns?.let { ensure(it.size == arity) { KaspError.ArityMismatch(predicate, it.size, arity, "toTable($table)") } }
    val target = columns?.joinToString(", ", " (", ")").orEmpty()
    val sql = buildString {
        append("INSERT INTO ")
        append(table)
        append(target)
        append(" VALUES (")
        append(List(arity) { "?" }.joinToString(", "))
        append(")")
    }
    database {
        dataSource.connection.use { c ->
            val autoCommit = c.autoCommit
            c.autoCommit = false
            try {
                c.prepareStatement(sql).use { st ->
                    for (atom in atoms) {
                        atom.args.forEachIndexed { i, t -> st.setObject(i + 1, sqlValue(t)) }
                        st.addBatch()
                    }
                    st.executeBatch()
                }
                c.commit()
            } catch (e: SQLException) {
                c.rollback()
                throw e
            } finally {
                c.autoCommit = autoCommit
            }
        }
    }
    return atoms.size
}

/** A minimal [DataSource] over [DriverManager], for a JDBC URL (as in `fromTable=t@jdbc:...`). */
public fun jdbcDataSource(url: String, user: String? = null, password: String? = null): DataSource =
    DriverManagerDataSource(url, user, password)

// ----------------------------------------------------------------------------------------------

context(_: Raise<KaspError>)
private fun checkIdentifier(name: String) {
    ensure(IDENTIFIER.matches(name)) { KaspError.DatabaseError("not a valid SQL identifier: '$name'") }
}

context(_: Raise<KaspError>)
private inline fun <T> database(block: () -> T): T = try {
    block()
} catch (e: SQLException) {
    raise(KaspError.DatabaseError(e.message ?: e.toString(), e))
}

context(_: Raise<KaspError>)
private fun columnsOf(dataSource: DataSource, sql: String, params: List<Any?> = emptyList()): List<String> =
    database {
        dataSource.connection.use { c ->
            c.prepareStatement(sql).use { st ->
                bind(st, params)
                st.executeQuery().use { rs ->
                    val md = rs.metaData
                    (1..md.columnCount).map { columnName(md.getColumnLabel(it)) }
                }
            }
        }
    }

private fun columnName(label: String): String = if (label == label.uppercase()) label.lowercase() else label

context(_: Raise<KaspError>)
private fun rows(
    dataSource: DataSource,
    sql: String,
    params: List<Any?>,
    predicate: String,
    mapper: Mapper,
): List<Atom> = database {
    dataSource.connection.use { c ->
        c.prepareStatement(sql).use { st ->
            bind(st, params)
            st.executeQuery().use { rs -> readAll(rs, predicate, mapper) }
        }
    }
}

private fun bind(st: PreparedStatement, params: List<Any?>) {
    params.forEachIndexed { i, p -> st.setObject(i + 1, p) }
}

private fun readAll(rs: ResultSet, predicate: String, mapper: Mapper): List<Atom> {
    val n = rs.metaData.columnCount
    val types = IntArray(n) { rs.metaData.getColumnType(it + 1) }
    return generateSequence { rs.takeIf { it.next() } }
        .map { row -> Atom(predicate, (1..n).map { termOf(row.value(it, types[it - 1]), mapper) }) }
        .toList()
}

/**
 * Dates and times are read as java.time values directly: going through java.sql.Timestamp converts
 * via the JVM's time zone, which moves local times that fall into a daylight saving gap.
 */
private fun ResultSet.value(column: Int, type: Int): Any? = try {
    when (type) {
        Types.TIMESTAMP -> getObject(column, LocalDateTime::class.java)
        Types.DATE -> getObject(column, LocalDate::class.java)
        Types.TIME -> getObject(column, LocalTime::class.java)
        else -> getObject(column)
    }
} catch (_: SQLFeatureNotSupportedException) {
    getObject(column)
}

/** SQL value -> term, following the same conventions as the object mapping. */
private fun termOf(value: Any?, mapper: Mapper): Term {
    val normalized: Any? = when (value) {
        null -> return NULL_TERM
        is java.sql.Date -> value.toLocalDate()
        is Timestamp -> value.toLocalDateTime()
        is Time -> value.toLocalTime()
        is Clob -> value.getSubString(1, value.length().toInt())
        is BigDecimal -> runCatching { value.longValueExact() }.getOrElse { value }
        else -> value
    }
    return recover({ mapper.encode(normalized) }) { Term.Str(normalized.toString()) }
}

/** Term -> SQL value: integers as numbers, `null` as SQL NULL, everything else as text. */
private fun sqlValue(t: Term): Any? = when (t) {
    NULL_TERM -> null
    is Term.Num -> t.value
    is Term.Str -> t.value
    is Term.Sym -> t.name
    else -> t.toString()
}

private class DriverManagerDataSource(
    private val url: String,
    private val user: String?,
    private val password: String?,
) : DataSource {
    private var logWriter: PrintWriter? = null
    private var timeout = 0

    override fun getConnection(): Connection =
        if (user == null) DriverManager.getConnection(url) else DriverManager.getConnection(url, user, password)

    override fun getConnection(username: String?, password: String?): Connection =
        DriverManager.getConnection(url, username, password)

    override fun getLogWriter(): PrintWriter? = logWriter
    override fun setLogWriter(out: PrintWriter?) {
        logWriter = out
    }

    override fun setLoginTimeout(seconds: Int) {
        timeout = seconds
    }

    override fun getLoginTimeout(): Int = timeout
    override fun getParentLogger(): Logger = throw SQLFeatureNotSupportedException()

    override fun <T> unwrap(iface: Class<T>): T =
        if (iface.isInstance(this)) iface.cast(this) else throw SQLException("not a wrapper for $iface")

    override fun isWrapperFor(iface: Class<*>): Boolean = iface.isInstance(this)

    override fun toString(): String = "DataSource($url)"
}
