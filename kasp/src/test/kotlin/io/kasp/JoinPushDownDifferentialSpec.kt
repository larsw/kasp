package io.kasp

import io.kasp.jdbc.fromQuery
import io.kasp.jdbc.fromTable
import io.kasp.jdbc.jdbcDataSource
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.ints.shouldBeGreaterThan
import io.kotest.matchers.shouldBe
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
import javax.sql.DataSource

/** Number of random cases; `-Dkasp.joinFuzz=10000` for a longer run. */
private val CASES = System.getProperty("kasp.joinFuzz")?.toIntOrNull() ?: 2000

/** Values that read as the same term from different column types: "1" and 1, "null" and NULL, 2.00 and 2. */
private val ints = Arb.of(-1, 0, 1, 2, 3).orNull(0.15)
private val texts = Arb.of("1", "2", "x", "y", "null", "007", "true", "Sales", "sales", "1.50").orNull(0.15)
private val decimals = Arb.of(BigDecimal("1"), BigDecimal("2.00"), BigDecimal("1.50"), BigDecimal("-1")).orNull(0.15)
private val bools = Arb.boolean().orNull(0.2)

private data class Tables(val a: List<List<Any?>>, val b: List<List<Any?>>, val c: List<List<Any?>>)

private val tables: Arb<Tables> = arbitrary {
    Tables(
        Arb.list(arbitrary { listOf(ints.bind(), texts.bind(), decimals.bind()) }, 0..12).bind(),
        Arb.list(arbitrary { listOf(texts.bind(), ints.bind(), bools.bind()) }, 0..12).bind(),
        Arb.list(arbitrary { listOf(ints.bind(), ints.bind()) }, 0..12).bind(),
    )
}

/** In-memory partners: facts of d/1 with mixed terms, and an object input e/1 of integers. */
private val dValues = listOf<Term>(Term.Num(1), Term.Num(2), Term.Sym("x"), Term.Str("1.50"), Term.Sym("null"), Term.Sym("true"), Term.Str("007"), Term.Sym("sales"))

private val relations = listOf("a" to 3, "b" to 3, "c" to 2, "d" to 1, "e" to 1)
private val constants = listOf("1", "2", "-1", "x", "y", "null", "\"007\"", "true", "sales", "\"Sales\"", "\"1.50\"", "\"1\"")
private val variables = listOf("X", "Y", "Z", "W")

/** A random positive atom over the variables, constants and `_`. */
private val atoms: Arb<Pair<String, Int>> = Arb.of(relations)

private fun Arb.Companion.atom(): Arb<String> = arbitrary {
    val (name, arity) = atoms.bind()
    val args = List(arity) {
        when (Arb.int(0..9).bind()) {
            in 0..5 -> Arb.of(variables).bind()
            in 6..7 -> Arb.of(constants).bind()
            else -> "_"
        }
    }
    "$name(${args.joinToString(", ")})"
}

private fun varsOf(literal: String): Set<String> = Regex("\\b[A-Z]\\b").findAll(literal).map { it.value }.toSet()

/** A safe body: positive atoms, then comparisons, negations and aggregates over their variables. */
private val bodies: Arb<Pair<List<String>, Set<String>>> = arbitrary {
    // Mostly joins of two or three atoms.
    val positives = Arb.list(Arb.atom(), Arb.of(1..3, 2..3, 2..3).bind()).bind()
    val bound = positives.flatMap(::varsOf).toSet()
    val extras = ArrayList<String>()
    if (bound.isNotEmpty()) {
        val v = Arb.of(bound.toList()).bind()
        when (Arb.int(0..9).bind()) {
            0, 1 -> extras += "$v ${Arb.of("=", "!=", "<", ">=").bind()} ${Arb.of(constants).bind()}"
            2 -> extras += "not ${Arb.of("a($v, _, _)", "b(_, $v, _)", "d($v)", "c($v, _)").bind()}"
            3 -> extras += "#count{ Q : ${Arb.of("b(Q, $v, _)", "c($v, Q)", "a(Q, $v, _)").bind()} } ${Arb.of("= 0", ">= 1", "< 2").bind()}"
            4 -> if (bound.size >= 2) extras += bound.take(2).joinToString(" != ")
            else -> Unit
        }
    }
    (positives + extras) to bound
}

/** Joins between columns of different types and with the in-memory relations: where SQL and ASP equality differ. */
private val joins: Arb<String> = Arb.of(
    "h(X) :- a(X, Y, _), b(Y, _, _).",
    "h(X) :- a(X, _, _), c(X, _).",
    "h(Y) :- b(Y, W, _), c(W, _), W != 0.",
    "h(Z) :- a(_, Y, Z), d(Y).",
    "h(Y) :- a(Y, _, _), b(Y, _, _).",
    "h(X) :- a(X, Y, _), b(_, Y, _).",
    "h(Z) :- a(_, _, Z), d(Z).",
    "h(Z) :- a(_, _, Z), b(Z, _, _).",
    "h(F) :- b(_, _, F), d(F).",
    "h(X) :- c(X, W), e(W).",
    "h(X, Y) :- a(X, Y, _), b(Y, X, _).",
    "h(W) :- c(W, X), a(X, sales, _).",
)

private val statements: Arb<String> = arbitrary { if (Arb.int(0..2).bind() == 0) joins.bind() else randomStatements.bind() }

private val randomStatements: Arb<String> = arbitrary {
    val (body, bound) = bodies.bind()
    val head = bound.shuffled(kotlin.random.Random(Arb.int(0..1000).bind())).take(Arb.int(0..2).bind())
    when (Arb.int(0..19).bind()) {
        0 -> ":- ${body.joinToString(", ")}."
        1 -> ":~ ${body.joinToString(", ")}. [1@1${head.joinToString("") { ", $it" }}]"
        // Conditions take no aggregates.
        2 -> if (head.isNotEmpty()) "{ s(${head.first()}) : ${body.filterNot { "#count" in it }.joinToString(", ")} } 1." else "h :- ${body.joinToString(", ")}."
        3 -> "d(${Arb.of(constants).bind()}) :- ${body.joinToString(", ")}."
        4 -> "{ s(${Arb.of("X", "Y").bind()}) : a(X, Y, _) } 1 :- ${Arb.atom().bind()}."
        else -> "h${if (head.isEmpty()) "" else head.joinToString(", ", "(", ")")} :- ${body.joinToString(", ")}."
    }
}

private val programs: Arb<String> = arbitrary {
    val show = Arb.of("#show h/0. #show h/1. #show h/2. #show s/1.", "#show h/0. #show h/1. #show h/2. #show s/1.", "#show h/1. #show s/1. #show b/3.", "").bind()
    show + "\n" + Arb.list(statements, 1..4).bind().joinToString("\n")
}

/** Counts the narrowed statements that a data source prepares. */
private class Counter {
    var semiJoins = 0
}

private fun counting(target: DataSource, counter: Counter): DataSource = proxy(DataSource::class.java, target, counter)

private fun <T : Any> proxy(iface: Class<T>, target: T, counter: Counter): T = iface.cast(
    Proxy.newProxyInstance(iface.classLoader, arrayOf(iface)) { _, method, args ->
        if (method.name == "prepareStatement" && " IN (" in (args[0] as String)) counter.semiJoins++
        val result = try {
            method.invoke(target, *args.orEmpty())
        } catch (e: InvocationTargetException) {
            throw e.targetException
        }
        @Suppress("UNCHECKED_CAST")
        when (val type = method.returnType) {
            Connection::class.java, PreparedStatement::class.java -> result?.let { proxy(type as Class<Any>, it, counter) }
            else -> result
        }
    },
)

/**
 * Differential test of the join push-down on H2: random programs that join two or three tables
 * (with NULLs, duplicates, and values that read as the same term from columns of different
 * types) with each other and with in-memory relations, solved with push-down on and off. The
 * answer sets, their order and their costs must be the same.
 */
internal class JoinPushDownDifferentialSpec : FunSpec({

    val db: DataSource = jdbcDataSource("jdbc:h2:mem:kasp_joins;DB_CLOSE_DELAY=-1")
    val counter = Counter()
    val counted = counting(db, counter)

    fun sql(vararg statements: String) {
        db.connection.use { c -> c.createStatement().use { st -> statements.forEach { st.execute(it) } } }
    }

    fun load(table: String, rows: List<List<Any?>>) {
        sql("DELETE FROM $table")
        if (rows.isEmpty()) return
        db.connection.use { c ->
            c.prepareStatement("INSERT INTO $table VALUES (${rows.first().joinToString(", ") { "?" }})").use { st ->
                rows.forEach { row ->
                    row.forEachIndexed { i, v -> st.setObject(i + 1, v) }
                    st.addBatch()
                }
                st.executeBatch()
            }
        }
    }

    fun answers(module: AspModule, pushDown: Boolean): List<String> {
        module.pushDown = pushDown
        return kasp { module.solve().map { a -> "$a ${a.cost}" }.toList() }
    }

    beforeSpec {
        sql(
            "CREATE TABLE A (x INT, y VARCHAR(10), z DECIMAL(6, 2))",
            "CREATE TABLE B (y VARCHAR(10), w INT, f BOOLEAN)",
            "CREATE TABLE C (w INT, x INT)",
        )
    }

    test("the answer sets, their order and costs are the same with and without push-down") {
        var narrowed = 0
        checkAll(CASES, PropTestConfig(seed = 22), tables, programs, Arb.int(0..3), Arb.list(Arb.of(dValues), 0..4)) { data, program, variant, d ->
            load("A", data.a)
            load("B", data.b)
            load("C", data.c)
            val module = aspModule {
                fromTable(counted, "A", "a")
                if (variant % 2 == 0) fromTable(counted, "B", "b") else fromQuery(counted, "SELECT y, w, f FROM B WHERE w IS NULL OR w > ?", "b", -100)
                if (variant < 2) fromTable(counted, "C", "c") else fromTable(counted, "C", "c", pushDown = false)
                facts(*d.map { Atom("d", listOf(it)) }.toTypedArray())
                input("e", listOf(1, 3))
                +program
            }
            val plain = answers(module, pushDown = false)
            counter.semiJoins = 0
            val pushed = answers(module, pushDown = true)
            if (counter.semiJoins > 0) narrowed++
            withClue("A ${data.a}\nB ${data.b}\nC ${data.c}\nd $d variant $variant\nprogram:\n$program") {
                pushed shouldBe plain
            }
        }
        println("JoinPushDownDifferentialSpec: $CASES cases, $narrowed with a semi-join pushed into SQL")
        withClue("programs with a semi-join pushed into SQL") { narrowed shouldBeGreaterThan CASES / 10 }
    }
})
