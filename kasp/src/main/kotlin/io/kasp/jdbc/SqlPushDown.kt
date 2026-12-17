package io.kasp.jdbc

import arrow.core.None
import arrow.core.Option
import arrow.core.Some
import arrow.core.none
import arrow.core.toOption
import io.kasp.mapping.Mapper
import io.kasp.module.ArgumentCondition
import io.kasp.module.Selection
import io.kasp.module.pushable
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Term
import java.math.BigDecimal
import java.math.BigInteger
import java.sql.Types

/*
 * SQL for a selection (see io.kasp.module.Selection): `SELECT * FROM table WHERE ...`, or
 * `SELECT * FROM (query) q WHERE ...` for a query, with every value a bind parameter.
 *
 * A row becomes a fact through termOf (Jdbc.kt), so a condition on a fact argument becomes a
 * condition on the column only where the inverse of that mapping is plain SQL. With the
 * built-in codecs:
 *  - integer columns give numbers, or `null` for SQL NULL, which ASP orders after every number:
 *    `= c`, `< c` and `<= c` push as is; `> c`, `>= c` and `!= c` hold for `null` as well and
 *    push as `(col op ? OR col IS NULL)`;
 *  - DECIMAL and NUMERIC columns give a number only for whole values (others become strings,
 *    which ASP orders after numbers): only `= c` with a number c is pushed;
 *  - character columns give a symbol, an integer or a quoted string (JASP's toString rule), and
 *    only the string `s` gives the term `s`, `"s"`, or the integer s in canonical form: `= c`
 *    with such a constant pushes as `col = 's'`; ordering comparisons are not pushed (SQL
 *    collations do not follow ASP's term order), nor is `null`, which SQL NULL gives too;
 *  - BOOLEAN columns give `true`/`false`: `= true` and `= false` are pushed.
 * Any other condition is left to the rules. A collation that ignores case or trailing spaces
 * only keeps more rows, which is safe.
 */

/** A column of a query result: its label (as reported, not lower-cased) and its java.sql.Types code. */
internal data class SqlColumn(val label: String, val type: Int)

/** An SQL statement with its bind parameters, in order. */
internal data class SqlQuery(val sql: String, val parameters: List<Any?>)

private val INTEGER_TYPES = setOf(Types.TINYINT, Types.SMALLINT, Types.INTEGER, Types.BIGINT)
private val DECIMAL_TYPES = setOf(Types.DECIMAL, Types.NUMERIC)
private val CHARACTER_TYPES = setOf(Types.CHAR, Types.VARCHAR, Types.LONGVARCHAR, Types.NCHAR, Types.NVARCHAR, Types.LONGNVARCHAR)

/** The Kotlin types that termOf encodes for the column types above; their codecs must be the built-in ones. */
private val ENCODED_TYPES = arrayOf(
    Int::class, Long::class, Short::class, Byte::class, BigInteger::class, BigDecimal::class, String::class, Boolean::class,
)

/** A condition of a WHERE clause: SQL text with `?` placeholders for [parameters]. */
private data class SqlCondition(val sql: String, val parameters: List<Any?>)

/**
 * The query that reads only the rows of [selection], or [None] if it cannot be narrowed (the
 * whole relation is needed, a condition cannot be expressed, or [mapper] has custom codecs for
 * the types that columns are read as). [base] is the statement the WHERE clause is appended to,
 * [baseParameters] its bind parameters, [columns] the columns it gives, and [quote] the
 * database's identifier quote string (`" "` when quoting is not supported).
 */
internal fun pushedQuery(
    base: String,
    baseParameters: List<Any?>,
    columns: List<SqlColumn>,
    quote: String,
    selection: Selection,
    mapper: Mapper,
): Option<SqlQuery> {
    if (!mapper.hasBuiltinCodecs(*ENCODED_TYPES)) return none()
    // Duplicate labels would make a column reference ambiguous.
    if (columns.map { it.label.lowercase() }.distinct().size != columns.size) return none()
    return selection
        .pushable { c -> columns.getOrNull(c.position).toOption().flatMap { column -> sqlCondition(column, quote, c) } }
        .map { alternatives ->
            val where = if (alternatives.isEmpty()) {
                "1 = 0"
            } else {
                alternatives.joinToString(" OR ") { conjunction -> conjunction.joinToString(" AND ", "(", ")") { it.sql } }
            }
            SqlQuery("$base WHERE $where", baseParameters + alternatives.flatten().flatMap { it.parameters })
        }
}

private fun sqlCondition(column: SqlColumn, quote: String, condition: ArgumentCondition): Option<SqlCondition> {
    val name = quoted(column.label, quote).getOrNull() ?: return none()
    val value = condition.value
    return when {
        column.type in INTEGER_TYPES && value is Term.Num -> Some(
            when (condition.op) {
                CmpOp.EQ, CmpOp.LT, CmpOp.LE -> SqlCondition("$name ${condition.op.symbol} ?", listOf(value.value))
                CmpOp.GT, CmpOp.GE -> SqlCondition("($name ${condition.op.symbol} ? OR $name IS NULL)", listOf(value.value))
                CmpOp.NE -> SqlCondition("($name <> ? OR $name IS NULL)", listOf(value.value))
            },
        )
        condition.op != CmpOp.EQ -> none()
        column.type in DECIMAL_TYPES && value is Term.Num -> Some(SqlCondition("$name = ?", listOf(BigDecimal.valueOf(value.value))))
        column.type in CHARACTER_TYPES -> characterValue(value).map { SqlCondition("$name = ?", listOf(it)) }
        column.type == Types.BOOLEAN -> when (value) {
            Term.TRUE -> Some(SqlCondition("$name = ?", listOf(true)))
            Term.FALSE -> Some(SqlCondition("$name = ?", listOf(false)))
            else -> none()
        }
        else -> none()
    }
}

/** The one string that a character column must hold to give [term], under JASP's toString rule. */
private fun characterValue(term: Term): Option<String> = when (term) {
    is Term.Num -> Some(term.value.toString())
    is Term.Sym -> if (term.name == "null") none() else Some(term.name)
    is Term.Str -> Some(term.value)
    else -> none()
}

/** [label] as a quoted identifier, or [None] when the database does not quote and the label needs it. */
private fun quoted(label: String, quote: String): Option<String> = when {
    quote.isNotBlank() -> Some(quote + label.replace(quote, quote + quote) + quote)
    PLAIN_IDENTIFIER.matches(label) -> Some(label)
    else -> none()
}

private val PLAIN_IDENTIFIER = Regex("[A-Za-z_][A-Za-z0-9_]*")
