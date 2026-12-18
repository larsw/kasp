package io.kasp

import arrow.core.None
import arrow.core.Some
import io.kasp.jdbc.SqlColumn
import io.kasp.jdbc.SqlQuery
import io.kasp.jdbc.pushedQuery
import io.kasp.mapping.Mapper
import io.kasp.mapping.NULL_TERM
import io.kasp.module.Alternative
import io.kasp.module.ArgumentCondition
import io.kasp.module.ArgumentIn
import io.kasp.module.JoinPlan
import io.kasp.module.SemiJoin
import io.kasp.module.Selection
import io.kasp.module.joinPlanOf
import io.kasp.module.resolve
import io.kasp.syntax.Atom
import io.kasp.syntax.CmpOp
import io.kasp.syntax.Signature
import io.kasp.syntax.Term
import io.kasp.syntax.parseProgram
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.shouldBe
import java.math.BigDecimal
import java.sql.Types

private val EMP = Signature("emp", 3)
private val DEPT = Signature("dept", 2)

private fun plan(program: String, signature: Signature = EMP): JoinPlan = joinPlanOf(kasp { parseProgram(program) }, signature)

private fun eq(position: Int, value: Term) = ArgumentCondition(position, CmpOp.EQ, value)

private val SALES = Term.Sym("sales")

private fun nums(vararg values: Long): Set<Term> = values.map { Term.Num(it) }.toSet()

/** A joining source that records the selection it is given and produces [atoms]. */
private class Probe(val atoms: List<Atom>) {
    var selection: Selection? = null
    var readAt = -1
}

private fun AspModule.probe(predicate: String, arity: Int, probe: Probe, clock: IntArray): AspModule = joiningSource(predicate, { null }) { select ->
    probe.selection = select(arity)
    probe.readAt = clock[0]++
    probe.atoms
}

private fun atom(predicate: String, vararg args: Any): Atom =
    Atom(predicate, args.map { if (it is Int) Term.Num(it.toLong()) else Term.Sym(it.toString()) })

/** Unit tests of the join push-down: the analysis, the resolution, the order of reads, and the SQL. */
internal class JoinPushDownSpec : FunSpec({

    context("analysis") {
        test("a variable shared with a positive atom of the same body is a semi-join, narrowed by the partner's conditions") {
            plan("#show r/1. r(X) :- emp(X, D, S), dept(D, sales).") shouldBe JoinPlan.AnyOf(
                listOf(Alternative(emptyList(), listOf(SemiJoin(1, DEPT, 0, listOf(eq(1, SALES)))))),
            )
        }

        test("comparisons with constants narrow the partner as well, and every shared position joins") {
            plan("#show r/1. r(X) :- emp(X, D, S), dept(D, X), D > 3.") shouldBe JoinPlan.AnyOf(
                listOf(
                    Alternative(
                        listOf(ArgumentCondition(1, CmpOp.GT, Term.Num(3))),
                        listOf(
                            SemiJoin(0, DEPT, 1, listOf(ArgumentCondition(0, CmpOp.GT, Term.Num(3)))),
                            SemiJoin(1, DEPT, 0, listOf(ArgumentCondition(0, CmpOp.GT, Term.Num(3)))),
                        ),
                    ),
                ),
            )
        }

        test("derived, negated and aggregated partners do not join") {
            plan("#show r/1. r(X) :- emp(X, D, S), dept(D, sales). dept(1, sales).") shouldBe JoinPlan.All
            plan("#show r/1. r(X) :- emp(X, D, S), dept(D, sales). { dept(D, hr) } :- emp(_, D, _).") shouldBe JoinPlan.All
            plan("#show r/1. r(X) :- emp(X, D, S), not dept(D, sales).") shouldBe JoinPlan.All
            plan("#show r/1. r(X) :- emp(X, D, S), #count{ N : dept(D, N) } = 0.") shouldBe JoinPlan.All
        }

        test("a body atom is not restricted by a choice element's condition, an element atom is restricted by both") {
            plan("#show c/1. 1 { c(X) : dept(D, X) } :- emp(X, D, S).") shouldBe JoinPlan.All
            plan("#show c/1. { c(X) : emp(X, D, S) } :- dept(D, sales).") shouldBe JoinPlan.AnyOf(
                listOf(Alternative(emptyList(), listOf(SemiJoin(1, DEPT, 0, listOf(eq(1, SALES)))))),
            )
        }

        test("a shown or read-back relation is read whole, whatever it joins with") {
            plan("r(X) :- emp(X, D, S), dept(D, sales).") shouldBe JoinPlan.All
            joinPlanOf(kasp { parseProgram("#show r/1. r(X) :- emp(X, D, S), dept(D, sales).") }, EMP, setOf("emp")) shouldBe JoinPlan.All
        }
    }

    context("resolution") {
        val join = SemiJoin(1, DEPT, 0, emptyList())
        val other = SemiJoin(1, Signature("div", 1), 0, emptyList())

        test("values become a membership; unknown values leave the join out") {
            JoinPlan.AnyOf(listOf(Alternative(listOf(eq(0, Term.Num(1))), listOf(join)))).resolve { Some(nums(1, 2)) } shouldBe
                Selection.AnyOf(listOf(listOf(eq(0, Term.Num(1)))), listOf(listOf(ArgumentIn(1, nums(1, 2)))))
            JoinPlan.AnyOf(listOf(Alternative(emptyList(), listOf(join)))).resolve { None } shouldBe Selection.All
        }

        test("an alternative whose partner has no values matches nothing; memberships on one argument intersect") {
            JoinPlan.AnyOf(listOf(Alternative(emptyList(), listOf(join)))).resolve { Some(emptySet()) } shouldBe Selection.AnyOf(emptyList())
            JoinPlan.AnyOf(listOf(Alternative(emptyList(), listOf(join, other)))).resolve { j -> Some(if (j == join) nums(1, 2) else nums(2, 3)) } shouldBe
                Selection.AnyOf(listOf(emptyList()), listOf(listOf(ArgumentIn(1, nums(2)))))
        }
    }

    context("order of reads") {
        test("a source is read after the relations it joins with, and gets their values") {
            val clock = intArrayOf(0)
            val emp = Probe(listOf(atom("emp", 1, "d1", 5), atom("emp", 2, "d2", 6)))
            val dept = Probe(listOf(atom("dept", "d1", "sales"), atom("dept", "d2", "hr"), atom("dept", "d3", "sales")))
            val module = aspModule {
                pushDown = true
                probe("emp", 3, emp, clock)
                probe("dept", 2, dept, clock)
                +"#show r/1. r(X) :- emp(X, D, S), dept(D, sales)."
            }
            kasp { module.solve().map { it.toString() }.toList() } shouldBe listOf("r(1)")
            dept.readAt shouldBe 0
            emp.readAt shouldBe 1
            // dept is constant-restricted and read first; emp gets the departments of sales.
            dept.selection shouldBe Selection.AnyOf(listOf(listOf(eq(1, SALES))))
            emp.selection shouldBe Selection.AnyOf(listOf(emptyList()), listOf(listOf(ArgumentIn(1, setOf(Term.Sym("d1"), Term.Sym("d3"))))))
        }

        test("facts and object inputs are known before any source is read") {
            val clock = intArrayOf(0)
            val emp = Probe(listOf(atom("emp", 1, "d1", 5)))
            val module = aspModule {
                pushDown = true
                probe("emp", 3, emp, clock)
                facts(atom("dept", "d1", "sales"))
                input("boss", listOf(7, 8))
                +"#show r/1. r(X) :- emp(X, D, S), dept(D, sales). r(X) :- emp(X, D, S), boss(S)."
            }
            kasp { module.solve().toList() }
            emp.selection shouldBe Selection.AnyOf(
                listOf(emptyList(), emptyList()),
                listOf(listOf(ArgumentIn(1, setOf(Term.Sym("d1")))), listOf(ArgumentIn(2, nums(7, 8)))),
            )
        }

        test("a join with the relation itself, or over the limit of values, is not pushed") {
            val clock = intArrayOf(0)
            val emp = Probe(listOf(atom("emp", 1, 2, 5)))
            val selfJoin = aspModule {
                pushDown = true
                probe("emp", 3, emp, clock)
                +"#show r/1. r(X) :- emp(X, M, _), emp(M, _, _)."
            }
            kasp { selfJoin.solve().toList() }
            emp.selection shouldBe Selection.All
            val limited = aspModule {
                pushDown = true
                probe("emp", 3, emp, clock)
                input("boss", listOf(7, 8, 9))
                +"#show r/1. r(X) :- emp(X, D, S), boss(S)."
            }
            limited.joinValuesLimit = 2
            kasp { limited.solve().toList() }
            emp.selection shouldBe Selection.All
            limited.joinValuesLimit = 3
            kasp { limited.solve().toList() }
            emp.selection shouldBe Selection.AnyOf(listOf(emptyList()), listOf(listOf(ArgumentIn(2, nums(7, 8, 9)))))
        }

        test("with push-down off, sources get everything and are read in order") {
            val clock = intArrayOf(0)
            val emp = Probe(listOf(atom("emp", 1, "d1", 5)))
            val dept = Probe(listOf(atom("dept", "d1", "sales")))
            val module = aspModule {
                probe("emp", 3, emp, clock)
                probe("dept", 2, dept, clock)
                +"#show r/1. r(X) :- emp(X, D, S), dept(D, sales)."
            }
            kasp { module.solve().toList() }
            emp.readAt shouldBe 0
            emp.selection shouldBe Selection.All
            dept.selection shouldBe Selection.All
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

        fun sql(vararg memberships: ArgumentIn, conditions: List<ArgumentCondition> = emptyList()) =
            pushedQuery("SELECT * FROM t", emptyList(), columns, "\"", Selection.AnyOf(listOf(conditions), listOf(memberships.toList())), Mapper.Default)

        test("an integer column takes the numbers, and IS NULL for null; terms it cannot give are left out") {
            sql(ArgumentIn(0, nums(1, 2) + setOf(SALES, NULL_TERM, Term.Str("1")))) shouldBe
                Some(SqlQuery("SELECT * FROM t WHERE ((\"ID\" IN (?, ?) OR \"ID\" IS NULL))", listOf(1L, 2L)))
            sql(ArgumentIn(0, setOf(SALES))) shouldBe Some(SqlQuery("SELECT * FROM t WHERE (1 = 0)", emptyList()))
        }

        test("a text column takes the one string of each value, and both NULL and 'null' for null") {
            sql(ArgumentIn(1, setOf(Term.Num(42), SALES, Term.Str("x y"), NULL_TERM, Term.Fn("f", listOf(Term.Num(1)))))) shouldBe Some(
                SqlQuery(
                    "SELECT * FROM t WHERE ((\"DEPT\" IN (?, ?, ?) OR \"DEPT\" IS NULL OR \"DEPT\" = ?))",
                    listOf("42", "sales", "x y", "null"),
                ),
            )
        }

        test("decimal and boolean columns take the values they can give") {
            sql(ArgumentIn(2, setOf(Term.Num(7), Term.Str("3.50"), Term.Str("3.5E+1x"), SALES)), ArgumentIn(3, setOf(Term.TRUE, SALES))) shouldBe Some(
                SqlQuery(
                    "SELECT * FROM t WHERE (\"AMOUNT\" IN (?, ?) AND \"ACTIVE\" IN (?))",
                    listOf(BigDecimal.valueOf(7), BigDecimal("3.50"), true),
                ),
            )
        }

        test("a membership on a column without exact values is left to the rules, with the conditions that remain") {
            sql(ArgumentIn(4, setOf(Term.Str("2026-12-18")))) shouldBe None
            sql(ArgumentIn(4, setOf(Term.Str("2026-12-18"))), conditions = listOf(eq(0, Term.Num(3)))) shouldBe
                Some(SqlQuery("SELECT * FROM t WHERE (\"ID\" = ?)", listOf(3L)))
        }
    }
})
