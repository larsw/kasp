package io.kasp

import arrow.core.None
import arrow.core.Some
import arrow.core.none
import io.kasp.jdbc.SqlColumn
import io.kasp.jdbc.SqlQuery
import io.kasp.jdbc.pushedQuery
import io.kasp.mapping.Mapper
import io.kasp.mapping.TermCodec
import io.kasp.module.ArgumentCondition
import io.kasp.module.Selection
import io.kasp.module.pushable
import io.kasp.module.selectionOf
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Signature
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.math.BigDecimal
import java.sql.Types

private val EMP = Signature("emp", 3)

private fun selection(program: String, protected: Set<String> = emptySet()): Selection =
    selectionOf(kasp { parseProgram(program) }, EMP, protected)

private fun cond(position: Int, op: CmpOp, value: Term) = ArgumentCondition(position, op, value)

private fun anyOf(vararg alternatives: List<ArgumentCondition>): Selection = Selection.AnyOf(alternatives.toList())

private val SALES = Term.Sym("sales")

internal data class EmpRow(val id: Int, val dept: String, val salary: Int)

/** Unit tests of the push-down analysis and of the SQL it is turned into. */
internal class PushDownSpec : FunSpec({

    context("analysis") {
        test("a constant in an argument position is a condition") {
            selection("#show r/1. r(X) :- emp(X, sales, S).") shouldBe anyOf(listOf(cond(1, CmpOp.EQ, SALES)))
        }

        test("comparisons with a constant in the same body are conditions, either way round") {
            selection("#show r/1. r(X) :- emp(X, D, S), S > 1000, 5 >= X.") shouldBe
                anyOf(listOf(cond(0, CmpOp.LE, Term.Num(5)), cond(2, CmpOp.GT, Term.Num(1000))))
            selection("#show r/1. r(X) :- emp(X, D, S), D = \"Sales\".") shouldBe
                anyOf(listOf(cond(1, CmpOp.EQ, Term.Str("Sales"))))
        }

        test("several uses give alternatives, and an alternative implied by another is dropped") {
            selection(
                """
                #show r/1.
                r(X) :- emp(X, sales, _).
                r(X) :- emp(X, sales, S), S > 10.
                :- emp(X, hr, S), S < 0.
                """,
            ) shouldBe anyOf(listOf(cond(1, CmpOp.EQ, SALES)), listOf(cond(1, CmpOp.EQ, Term.Sym("hr")), cond(2, CmpOp.LT, Term.Num(0))))
        }

        test("weak constraints and choice conditions are uses too") {
            selection("#show pick/1. { pick(X) : emp(X, sales, _) }. :~ pick(X), emp(X, D, S), S > 3. [S@1, X]") shouldBe
                anyOf(listOf(cond(1, CmpOp.EQ, SALES)), listOf(cond(2, CmpOp.GT, Term.Num(3))))
        }

        test("a comparison in the rule body restricts an atom in a choice condition") {
            selection("#show pick/2. { pick(X, Y) : emp(X, Y, S) } :- limit(Y), Y = sales. limit(sales).") shouldBe
                anyOf(listOf(cond(1, CmpOp.EQ, SALES)))
        }

        test("a relation that no rule uses and that is not shown is not needed at all") {
            selection("#show r/1. r(1).") shouldBe anyOf()
        }

        test("the whole relation is read when it is shown") {
            selection("r(X) :- emp(X, sales, S).") shouldBe Selection.All
            selection("#show r/1. #show emp/3. r(X) :- emp(X, sales, S).") shouldBe Selection.All
        }

        test("the whole relation is read when one use is unrestricted") {
            selection("#show r/1. r(X) :- emp(X, sales, S). r(X) :- emp(X, D, S), D != X.") shouldBe Selection.All
        }

        test("negation, aggregates, heads and object reading disable the push-down") {
            selection("#show r/1. r(X) :- p(X), not emp(X, sales, 1). p(1).") shouldBe Selection.All
            selection("#show r/1. r(N) :- N = #count{ X : emp(X, sales, S) }.") shouldBe Selection.All
            selection("#show r/1. r(X) :- emp(X, sales, S). emp(9, sales, 9).") shouldBe Selection.All
            selection("#show r/1. r(X) :- emp(X, sales, S). { emp(9, hr, 9) }.") shouldBe Selection.All
            selection("#show r/1. r(X) :- emp(X, sales, S).", protected = setOf("emp")) shouldBe Selection.All
            // -emp adds the constraint :- emp(X, Y, Z), -emp(X, Y, Z), an unrestricted use.
            selection("#show r/1. r(X) :- emp(X, sales, S). -emp(1, hr, 2).") shouldBe Selection.All
        }

        test("other arities are other relations") {
            selection("#show r/1. r(X) :- emp(X, Y). r(X) :- emp(X, 1, S).") shouldBe anyOf(listOf(cond(1, CmpOp.EQ, Term.Num(1))))
        }

        test("arguments that are not constants or variables are not conditions") {
            selection("#show r/1. r(X) :- emp(X, f(D), S).") shouldBe Selection.All
            selection("#show r/1. r(X) :- emp(X, D, S), S > X + 1, D < #sup.") shouldBe Selection.All
        }

        test("modules apply named notation and #const before the analysis; push-down is off until switched on") {
            val module = aspModule {
                pushDown = true
                schema("emp", "id", "dept", "salary")
                constant("floor", 100)
                +"#show r/1. r(X) :- emp(id: X, dept: sales, salary: S), S >= floor."
            }
            kasp { module.selection("emp", 3) } shouldBe anyOf(listOf(cond(1, CmpOp.EQ, SALES), cond(2, CmpOp.GE, Term.Num(100))))
            kasp { module.selection("emp", 2) } shouldBe anyOf()
            module.output<EmpRow>("emp")
            kasp { module.selection("emp", 3) } shouldBe Selection.All
            val off = aspModule { +"#show r/1. r(X) :- emp(X, sales, S)." }
            kasp { off.selection("emp", 3) } shouldBe Selection.All
            off.pushDown = true
            kasp { off.selection("emp", 3) } shouldBe anyOf(listOf(cond(1, CmpOp.EQ, SALES)))
        }
    }

    context("pushable") {
        val numbersOnly = { c: ArgumentCondition -> if (c.value is Term.Num) Some(c.toString()) else none() }

        test("conditions that cannot be translated are left out") {
            anyOf(listOf(cond(0, CmpOp.EQ, Term.Num(1)), cond(1, CmpOp.EQ, SALES))).pushable(numbersOnly) shouldBe
                Some(listOf(listOf("#0 = 1")))
        }

        test("an alternative without translatable conditions means the whole relation") {
            anyOf(listOf(cond(0, CmpOp.EQ, Term.Num(1))), listOf(cond(1, CmpOp.EQ, SALES))).pushable(numbersOnly) shouldBe None
            Selection.All.pushable(numbersOnly) shouldBe None
        }

        test("no alternatives means no rows") {
            anyOf().pushable(numbersOnly) shouldBe Some(emptyList())
        }
    }

    context("SQL") {
        val columns = listOf(
            SqlColumn("ID", Types.INTEGER),
            SqlColumn("DEPT", Types.VARCHAR),
            SqlColumn("AMOUNT", Types.DECIMAL),
            SqlColumn("ACTIVE", Types.BOOLEAN),
            SqlColumn("DAY", Types.DATE),
        )

        fun sql(vararg alternatives: List<ArgumentCondition>, cols: List<SqlColumn> = columns, quote: String = "\"", mapper: Mapper = Mapper.Default) =
            pushedQuery("SELECT * FROM t", listOf("p"), cols, quote, anyOf(*alternatives), mapper)

        test("integer comparisons keep NULL where ASP's term order does") {
            sql(listOf(cond(0, CmpOp.EQ, Term.Num(1)), cond(0, CmpOp.LT, Term.Num(9))), listOf(cond(0, CmpOp.GE, Term.Num(3))), listOf(cond(0, CmpOp.NE, Term.Num(4)))) shouldBe
                Some(
                    SqlQuery(
                        "SELECT * FROM t WHERE (\"ID\" = ? AND \"ID\" < ?) OR ((\"ID\" >= ? OR \"ID\" IS NULL)) OR ((\"ID\" <> ? OR \"ID\" IS NULL))",
                        listOf("p", 1L, 9L, 3L, 4L),
                    ),
                )
        }

        test("text, decimal and boolean columns take equalities with the value the column must hold") {
            sql(
                listOf(cond(1, CmpOp.EQ, SALES)),
                listOf(cond(1, CmpOp.EQ, Term.Num(42)), cond(2, CmpOp.EQ, Term.Num(7))),
                listOf(cond(1, CmpOp.EQ, Term.Str("New York")), cond(3, CmpOp.EQ, Term.TRUE)),
            ) shouldBe Some(
                SqlQuery(
                    "SELECT * FROM t WHERE (\"DEPT\" = ?) OR (\"DEPT\" = ? AND \"AMOUNT\" = ?) OR (\"DEPT\" = ? AND \"ACTIVE\" = ?)",
                    listOf("p", "sales", "42", BigDecimal.valueOf(7), "New York", true),
                ),
            )
        }

        test("conditions without an SQL form are left to the rules") {
            // ordering on text, null, a symbol on an integer column, an ordering on a decimal, dates
            sql(listOf(cond(1, CmpOp.GT, SALES), cond(1, CmpOp.EQ, Term.Sym("null")), cond(0, CmpOp.EQ, SALES), cond(2, CmpOp.LT, Term.Num(1)), cond(4, CmpOp.EQ, Term.Str("2026-12-14")), cond(0, CmpOp.EQ, Term.Num(2)))) shouldBe
                Some(SqlQuery("SELECT * FROM t WHERE (\"ID\" = ?)", listOf("p", 2L)))
            sql(listOf(cond(1, CmpOp.GT, SALES))) shouldBe None
        }

        test("no alternatives read no rows") {
            sql() shouldBe Some(SqlQuery("SELECT * FROM t WHERE 1 = 0", listOf("p")))
        }

        test("identifiers are quoted with the database's quote string, or left alone when plain") {
            val odd = listOf(SqlColumn("we\"ird", Types.INTEGER), SqlColumn("plain", Types.INTEGER))
            sql(listOf(cond(0, CmpOp.EQ, Term.Num(1))), cols = odd).map { it.sql } shouldBe Some("SELECT * FROM t WHERE (\"we\"\"ird\" = ?)")
            sql(listOf(cond(0, CmpOp.EQ, Term.Num(1))), cols = odd, quote = " ") shouldBe None
            sql(listOf(cond(1, CmpOp.EQ, Term.Num(1))), cols = odd, quote = " ").map { it.sql } shouldBe Some("SELECT * FROM t WHERE (plain = ?)")
        }

        test("nothing is pushed with duplicate column labels or custom codecs for column types") {
            sql(listOf(cond(0, CmpOp.EQ, Term.Num(1))), cols = listOf(SqlColumn("a", Types.INTEGER), SqlColumn("A", Types.INTEGER))) shouldBe None
            val custom = Mapper {
                codec(
                    String::class,
                    object : TermCodec<String> {
                        override fun encode(value: String): Term = Term.Str(value.lowercase())
                        override fun decode(term: Term) = Some((term as Term.Str).value)
                    },
                )
            }
            sql(listOf(cond(0, CmpOp.EQ, Term.Num(1))), mapper = custom) shouldBe None
        }
    }
})
