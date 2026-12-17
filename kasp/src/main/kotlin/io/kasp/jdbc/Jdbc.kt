package io.kasp.jdbc

import arrow.core.raise.Raise
import arrow.core.raise.context.ensure
import arrow.core.raise.context.raise
import arrow.core.Either
import arrow.core.None
import arrow.core.getOrElse
import arrow.core.raise.recover
import arrow.core.Option
import arrow.core.Some
import io.kasp.AnswerSet
import io.kasp.AspModule
import io.kasp.KaspError
import io.kasp.mapping.Mapper
import io.kasp.mapping.NULL_TERM
import io.kasp.module.Selection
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
 *
 * Push-down is opt-in: when [AspModule.pushDown] is on (off by default), the conditions under
 * which the rules can use a row become a `WHERE` clause, so only those rows are read; see
 * [AspModule.selectiveSource] for when that is the case. [pushDown] = `false` opts this source
 * out. The answer sets are the same, but a relation that is not shown is read back as only the
 * rows that were read, and the answer-set order can differ; use `output()` for relations read
 * back.
 */
public fun AspModule.fromTable(
    dataSource: DataSource,
    table: String,
    predicate: String = table.lowercase(),
    pushDown: Boolean = true,
): AspModule {
    val sql = "SELECT * FROM $table"
    return selectiveSource(
        predicate,
        { checkIdentifier(table); columnsOf(dataSource, "$sql WHERE 1 = 0") },
        { selection ->
            checkIdentifier(table)
            read(dataSource, SqlQuery(sql, emptyList()), sql, predicate, mapper, pushedSelection(pushDown && this@fromTable.pushDown, selection))
        },
    )
}

/** The signature of 0.3.0, kept for binary compatibility; use the overload with `pushDown`. */
@Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
public fun AspModule.fromTable(dataSource: DataSource, table: String, predicate: String = table.lowercase()): AspModule =
    fromTable(dataSource, table, predicate, true)

/**
 * Maps the result of an SQL query to facts of [predicate]; [parameters] are bound to the `?`
 * placeholders. The query's column labels become the predicate's columns.
 *
 * Push-down is opt-in: when [AspModule.pushDown] is on (off by default), the conditions under
 * which the rules can use a row are applied to the query as `SELECT * FROM (sql) q WHERE ...`;
 * if the database rejects that statement, the query is run as given. [pushDown] = `false` opts
 * this source out. See [fromTable] for its effects on read-back and answer-set order.
 */
public fun AspModule.fromQuery(
    dataSource: DataSource,
    sql: String,
    predicate: String,
    vararg parameters: Any?,
    pushDown: Boolean = true,
): AspModule {
    val params = parameters.toList()
    return selectiveSource(
        predicate,
        { columnsOf(dataSource, "SELECT * FROM ($sql) q WHERE 1 = 0", params) },
        { selection -> read(dataSource, SqlQuery(sql, params), "SELECT * FROM ($sql) q", predicate, mapper, pushedSelection(pushDown && this@fromQuery.pushDown, selection)) },
    )
}

/** The signature of 0.3.0, kept for binary compatibility; use the overload with `pushDown`. */
@Deprecated("Binary compatibility with 0.3.0 only", level = DeprecationLevel.HIDDEN)
public fun AspModule.fromQuery(dataSource: DataSource, sql: String, predicate: String, vararg parameters: Any?): AspModule =
    fromQuery(dataSource, sql, predicate, *parameters, pushDown = true)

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

private fun pushedSelection(pushDown: Boolean, selection: (Int) -> Selection): Option<(Int) -> Selection> =
    if (pushDown) Some(selection) else None

/**
 * Reads [plain], or, when [selection] narrows the relation, [filterable] with a WHERE clause for
 * it. Only an SQL error of the narrowed statement itself (preparing, running or reading it)
 * makes the plain read run instead, with a warning in the `io.kasp` log; a failure to get a
 * connection is raised as it is.
 */
context(_: Raise<KaspError>)
private fun read(
    dataSource: DataSource,
    plain: SqlQuery,
    filterable: String,
    predicate: String,
    mapper: Mapper,
    selection: Option<(Int) -> Selection>,
): List<Atom> {
    val narrowed = selection.flatMap { select ->
        val (columns, quote) = columnInfo(dataSource, "$filterable WHERE 1 = 0", plain.parameters)
        pushedQuery(filterable, plain.parameters, columns, quote, select(columns.size), mapper)
    }
    return narrowed.fold(
        { rows(dataSource, plain.sql, plain.parameters, predicate, mapper) },
        { query ->
            database { dataSource.connection.use { statementRows(it, query, predicate, mapper) } }
                .getOrElse { rejection ->
                    LOG.log(
                        System.Logger.Level.WARNING,
                        "push-down: the database rejected the narrowed statement for '$predicate' " +
                            "(${rejection.message}); reading the whole relation instead. Statement: ${query.sql}",
                    )
                    rows(dataSource, plain.sql, plain.parameters, predicate, mapper)
                }
        },
    )
}

private val LOG = System.getLogger("io.kasp")

/** Runs [query] on [connection]; an [SQLException] of the statement is returned, not thrown. */
private fun statementRows(connection: Connection, query: SqlQuery, predicate: String, mapper: Mapper): Either<SQLException, List<Atom>> =
    Either.catchOrThrow<SQLException, List<Atom>> {
        connection.prepareStatement(query.sql).use { st ->
            bind(st, query.parameters)
            st.executeQuery().use { rs -> readAll(rs, predicate, mapper) }
        }
    }

/** The columns (raw labels and types) of [sql]'s result, and the database's identifier quote string. */
context(_: Raise<KaspError>)
private fun columnInfo(dataSource: DataSource, sql: String, params: List<Any?>): Pair<List<SqlColumn>, String> =
    database {
        dataSource.connection.use { c ->
            val quote = c.metaData.identifierQuoteString ?: " "
            c.prepareStatement(sql).use { st ->
                bind(st, params)
                st.executeQuery().use { rs ->
                    val md = rs.metaData
                    (1..md.columnCount).map { SqlColumn(md.getColumnLabel(it), md.getColumnType(it)) } to quote
                }
            }
        }
    }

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
