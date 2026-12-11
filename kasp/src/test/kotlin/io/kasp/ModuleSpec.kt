package io.kasp

import arrow.core.Option
import arrow.core.raise.either
import io.kasp.mapping.AspAssociation
import io.kasp.mapping.AspId
import io.kasp.mapping.Mapper
import io.kasp.syntax.Atom
import io.kasp.syntax.Term
import io.kotest.assertions.arrow.core.shouldBeLeft
import io.kotest.assertions.arrow.core.shouldBeNone
import io.kotest.assertions.arrow.core.shouldBeSome
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.core.spec.style.FunSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.types.shouldBeSameInstanceAs
import jakarta.persistence.ElementCollection
import jakarta.persistence.Entity
import jakarta.persistence.GeneratedValue
import jakarta.persistence.Id
import jakarta.persistence.JoinTable
import jakarta.persistence.ManyToOne
import jakarta.persistence.OneToMany
import jakarta.persistence.Table
import java.time.LocalDate

// ------------------------------------------------------------------------------------------------
// Figure 1: 3-colorability
// ------------------------------------------------------------------------------------------------

internal data class Arc(val start: String, val end: String)
internal data class Colored(val node: String, val color: String)

internal class Graph {
    private val arcs = mutableSetOf<Arc>()
    private val nodes = mutableSetOf<String>()

    fun addNode(id: String) {
        nodes += id
    }

    fun addArc(from: String, to: String) {
        arcs += Arc(from, to)
    }

    /** A 3-coloring, or `None` if there is none (JASP's `if_no_answerset { res = null; }`). */
    fun compute3Coloring(): Option<Set<Colored>> = kasp {
        aspModule {
            input("arc", arcs)
            input("node", nodes)
            +"""
                col(X,red) | col(X,green) | col(X,blue) :- node(X).
                :- col(X,C), col(Y,C), arc(X,Y).
            """
        }.first(relation<Colored>("col"))
    }
}

// ------------------------------------------------------------------------------------------------
// Figure 4 and named notation
// ------------------------------------------------------------------------------------------------

internal enum class Gender { F, M }
internal data class Human(val name: String, val gender: Gender, val height: Int = 180)
internal data class Membership(val name: String, val gender: Gender)

// ------------------------------------------------------------------------------------------------
// Navigation: [b.flights.passengers.passport]
// ------------------------------------------------------------------------------------------------

internal data class Passport(@AspId val number: String, val country: String)
internal data class Traveller(@AspId val name: String, val passport: Passport)
internal data class Flight(
    @AspId val code: String,
    @AspAssociation val crew: Set<Traveller>,
    @AspAssociation val passengers: Set<Traveller>,
)
internal data class AirCompany(@AspId val name: String, @AspAssociation val flights: List<Flight>)
internal data class Office(@AspId val code: String, val address: Address)

// ------------------------------------------------------------------------------------------------
// Figures 5 and 6: team building, mapped with JPA annotations
// ------------------------------------------------------------------------------------------------

@Entity
internal data class Skill(@Id val name: String, val isCrucial: Boolean, val isHeavy: Boolean)

@Entity
internal data class Employee(
    @Id val id: Int,
    val name: String,
    @OneToMany @JoinTable(name = "hasSkill") val skills: Set<Skill>,
)

@Entity
internal data class Shift(
    @Id val id: Int,
    val date: LocalDate,
    val duration: Int,
    @ElementCollection val neededEmp: Map<Skill, Int>,
    @OneToMany @JoinTable(name = "excluded") val excluded: Set<Employee>,
)

@Entity
internal data class AllocationDiary(@Id val id: Int, @ManyToOne val employee: Employee, @ManyToOne val skill: Skill, val date: LocalDate)

@Entity
@Table(name = "calendar")
internal data class WorkCalendar(
    @Id val id: Int,
    @ManyToOne val employee: Employee,
    val date: LocalDate,
    val isAbsent: Boolean,
    val dayHours: Int,
    val weekHours: Int,
    val weekOvertime: Int,
)

@Entity
internal data class Allocation(
    @Id @GeneratedValue val id: Int,
    @ManyToOne val employee: Employee,
    @ManyToOne val shift: Shift,
    @ManyToOne val skill: Skill,
)

internal class NoAllocationFound : Exception("No allocation found")

/** Figure 6, line by line (`fromDB` sources are passed in as objects here; see JdbcSpec). */
internal fun computeTeam(
    s: Shift,
    e: Set<Employee>,
    maxGap: Int,
    calendar: List<WorkCalendar>,
    diary: List<AllocationDiary>,
): Set<Allocation> {
    var teams: Set<Allocation> = emptySet()
    val teambuilding = aspModule("teambuilding") {
        input("lastAllocation", diary)
        input("calendar", calendar)
        input("shift", s, alias = "s")
        input("employee", e, alias = "e")
    }
    val assign = teambuilding.output<Allocation>("assign")
    teambuilding += """
        assign(employee: Em, shift: Sh, skill: Sk) | nAssign(Em,Sh,Sk) :- canBeAssigned(Em,Sh,Sk).

        canBeAssigned(Em,Sh,Sk) :-
            [e.hasSkill](Em,Sk),
            [s.neededEmp](Sh,Sk,_),
            not exceedTimeLimit(Em,Sh),
            not absent(Em,Sh), not [s.excluded](Sh,Em).

        absent(E,Sh) :- shift(id: Sh, date: D), calendar(date: D, employee: E, isAbsent: true).
    """
    val max = listOf("dayHours" to 12, "weekHours" to 36, "weekOvertime" to 10)
    for ((column, limit) in max) {
        teambuilding += """
            exceedTimeLimit(E,Sh) :- shift(id: Sh, date: D, duration: Dur),
                calendar(date: D, employee: E, $column: M), Dur + M > $limit.
        """
    }
    teambuilding += """
        :- [s.neededEmp](Sh,Sk,EmpNum), #count{Em : assign(_,Em,Sh,Sk)} != EmpNum.

        :- assign(_,Em,Sh,Sk1), assign(_,Em,Sh,Sk2), Sk1 != Sk2.
        :- assign(_,Em,Sh1,_), assign(_,Em,Sh2,_), Sh1 != Sh2.

        prefByTurnover(Em1,Em2,Sh,Sk) :-
            skill(name: Sk, isHeavy: true),
            canBeAssigned(Em1,Sh,Sk), canBeAssigned(Em2,Sh,Sk),
            lastAllocation(employee: Em1, skill: Sk, date: Date1),
            lastAllocation(employee: Em2, skill: Sk, date: Date2), Date1 < Date2.

        :- prefByTurnover(Em1,Em2,Sh,Sk), assign(_,Em2,Sh,Sk),
           not assign(employee: Em1, shift: Sh, skill: Sk).

        prefByFairness(Em1,Em2,Sh,Sk) :-
            canBeAssigned(Em1,Sh,Sk), canBeAssigned(Em2,Sh,Sk), shift(Sh,D,_),
            calendar(date: D, employee: Em1, weekHours: Wh1),
            calendar(date: D, employee: Em2, weekHours: Wh2),
            Wh1 + ${maxGap} < Wh2.

        :- prefByFairness(Em1,Em2,Sh,Sk), assign(_,Em2,Sh,Sk),
           not assign(employee: Em1, shift: Sh, skill: Sk).
    """
    kasp {
        teambuilding.solve(SolveOptions(models = 1))
            .forEachAnswerSet(ifNone = { throw NoAllocationFound() }) { answer -> teams = answer[assign] }
    }
    return teams
}

internal class ModuleSpec : FunSpec({

    context("Figure 1: 3-colorability with in/out mappings") {
        test("a triangle is 3-colorable") {
            val g = Graph().apply {
                listOf("a", "b", "c").forEach(::addNode)
                addArc("a", "b"); addArc("b", "c"); addArc("c", "a")
            }
            val coloring = g.compute3Coloring().shouldBeSome()
            coloring.map { it.node }.toSet() shouldBe setOf("a", "b", "c")
            coloring.map { it.color }.toSet() shouldBe setOf("red", "green", "blue")
        }

        test("K4 is not (if_no_answerset)") {
            val g = Graph().apply {
                val ns = listOf("a", "b", "c", "d")
                ns.forEach(::addNode)
                for (x in ns) for (y in ns) if (x < y) addArc(x, y)
            }
            g.compute3Coloring().shouldBeNone()
        }

        test("first tells no answer set (None) from an answer set without such atoms (Some(emptySet()))") {
            val col = relation<Colored>("col")
            kasp { aspModule { +"node(a)." }.first(col) } shouldBeSome emptySet()
            kasp { aspModule { +"node(a). :- node(a)." }.first(col) }.shouldBeNone()
        }

        test("all answer sets are enumerated lazily") {
            val module = aspModule {
                input("node", listOf("a", "b", "c"))
                input("arc", listOf(Arc("a", "b"), Arc("b", "c"), Arc("c", "a")))
                +"col(X,red) | col(X,green) | col(X,blue) :- node(X). :- col(X,C), col(Y,C), arc(X,Y)."
            }
            val col = module.output<Colored>("col")
            val colorings = kasp { module.solve().map { it[col] }.toList() }
            colorings shouldHaveSize 6
            colorings.toSet() shouldHaveSize 6
        }
    }

    context("Figure 4: dynamic module composition") {
        val people = listOf(Human("ann", Gender.F), Human("bob", Gender.M), Human("cid", Gender.M))

        fun teams(forceMixedGenders: Boolean): List<Set<Membership>> {
            val m1 = aspModule("m1")
            m1.input("people", people)
            m1 += """
                inTeam(X,G) | outTeam(X,G) :- people(name: X, gender: G).
                :- #count{X : inTeam(X,G)} > 2.
            """
            if (forceMixedGenders) {
                m1 += ":- inTeam(X,G), inTeam(Y,G), X != Y."
            }
            val inTeam = m1.output<Membership>("inTeam")
            return kasp { m1.solve().map { it[inTeam] }.toList() }
        }

        test("increments accumulate rules; solving happens on demand") {
            teams(forceMixedGenders = false) shouldHaveSize 7
            val mixed = teams(forceMixedGenders = true)
            mixed shouldHaveSize 6
            mixed.none { team -> team.size == 2 && team.all { it.gender == Gender.M } } shouldBe true
        }

        test("inputs are mapped when the module is executed, not when declared") {
            val names = mutableListOf("x")
            val module = aspModule { input("n", names); +"count(C) :- C = #count{N : n(N)}." }
            kasp { module.solve().single() }.contains("count(1)") shouldBe true
            names += "y"
            kasp { module.solve().single() }.contains("count(2)") shouldBe true
        }
    }

    context("host environment access") {
        test("\${expr} becomes Kotlin string templates") {
            val dyn = aspModule("dyn")
            for (i in 1..10) dyn += "a(${i},${i + 1})."
            val atoms = kasp { dyn.solve().single() }.atoms("a")
            atoms shouldHaveSize 10
            ("a(10,11)" in kasp { dyn.solve().single() }) shouldBe true
        }

        test("term() renders host values safely, and constants can be set") {
            val city = "New York"
            val module = aspModule {
                constant("limit", 3)
                +"""lives(${term(city)}). n(1..limit)."""
            }
            val answer = kasp { module.solve().single() }
            ("lives(\"New York\")" in answer) shouldBe true
            answer.atoms("n") shouldHaveSize 3
            kasp { module.solve(SolveOptions(constants = mapOf("limit" to term(5)))).single() }.atoms("n") shouldHaveSize 5
        }
    }

    context("named non-positional notation") {
        test("veryTall(X) :- person(name: X, height: H), H > 200") {
            val module = aspModule {
                input("person", listOf(Human("ann", Gender.F, 205), Human("bob", Gender.M, 190)))
                +"veryTall(X) :- person(name: X, height: H), H > 200."
            }
            kasp { module.solve().single() }.atoms("veryTall").map { it.toString() } shouldBe listOf("veryTall(ann)")
        }

        test("declared schemas enable named notation for plain predicates") {
            val module = aspModule {
                schema("edge", "from", "to")
                +"edge(1,2). edge(2,3). start(X) :- edge(from: X)."
            }
            kasp { module.solve().single() }.atoms("start") shouldHaveSize 2
        }

        test("named notation needs a schema") {
            either { aspModule { +"p(X) :- q(name: X)." }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownSchema>()
        }

        test("the rewritten program can be inspected") {
            val module = aspModule {
                input("person", listOf(Human("ann", Gender.F)))
                +"tall(X) :- person(name: X, height: H), H > 200."
            }
            kasp { module.program() }.toString() shouldBe "tall(X) :- person(X,_,H), H>200."
        }
    }

    context("navigating associations") {
        val alice = Traveller("alice", Passport("N1", "no"))
        val bruno = Traveller("bruno", Passport("I7", "it"))
        val carla = Traveller("carla", Passport("I9", "it"))
        val b = AirCompany(
            "kair",
            listOf(
                Flight("K1", crew = setOf(carla), passengers = setOf(alice)),
                Flight("K2", crew = setOf(carla), passengers = setOf(alice, bruno)),
            ),
        )

        test("[b.flights.passengers.passport] joins along the path") {
            val module = aspModule {
                input("company", b, alias = "b")
                +"""
                    p(N) :- [b.flights.passengers.passport](_, N).
                    italian(T) :- [b.flights.passengers](_, T), traveller(name: T, passport: N), passport(N, it).
                    country(C) :- [b.flights.passengers.passport.country](_, C).
                """
            }
            val answer = kasp { module.solve().single() }
            answer.atoms("p").map { it.toString() }.toSet() shouldBe setOf("p(\"N1\")", "p(\"I7\")")
            answer.atoms("italian").map { it.toString() } shouldBe listOf("italian(bruno)")
            answer.atoms("country").map { it.toString() }.toSet() shouldBe setOf("country(no)", "country(it)")
        }

        test("navigation paths are validated") {
            either { aspModule { input("company", b, alias = "b"); +"p(N) :- [b.planes](_, N)." }.solve() }
                .shouldBeLeft().shouldBeInstanceOf<KaspError.UnknownColumn>().column shouldBe "planes"
            either { aspModule { input("company", b, alias = "b"); +"p(N) :- [b.flights](N)." }.solve() }
                .shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>()
        }

        test("navigation reaches embedded values, but not transient properties") {
            val module = aspModule {
                input("office", listOf(Office("hq", Address("Oslo", 150))), alias = "o")
                +"city(O, C) :- [o.address](O, C, _)."
            }
            kasp { module.solve().single() }.atoms("city").map { it.toString() } shouldBe listOf("city(hq,\"Oslo\")")
            either { aspModule { input("emp", listOf(Emp(1, "Ann")), alias = "e"); +"c(E, C) :- [e.cache](E, C)." }.solve() }
                .shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>().detail shouldBe "'cache' is transient"
        }
    }

    context("Figure 6: team building") {
        val welding = Skill("welding", isCrucial = false, isHeavy = true)
        val driving = Skill("driving", isCrucial = false, isHeavy = false)
        val firstAid = Skill("firstAid", isCrucial = true, isHeavy = false)
        val ann = Employee(1, "Ann", setOf(welding, driving))
        val bob = Employee(2, "Bob", setOf(welding))
        val cid = Employee(3, "Cid", setOf(driving))
        val dan = Employee(4, "Dan", setOf(welding, firstAid))
        val eve = Employee(5, "Eve", setOf(firstAid))
        val fay = Employee(6, "Fay", setOf(welding))
        val gus = Employee(7, "Gus", setOf(welding))
        val employees = setOf(ann, bob, cid, dan, eve, fay, gus)
        val day = LocalDate.of(2026, 12, 14)
        val shift = Shift(10, day, 8, mapOf(welding to 1, driving to 1, firstAid to 1), excluded = setOf(eve))

        fun calendar(absent: Set<Employee> = setOf(bob)): List<WorkCalendar> = listOf(
            WorkCalendar(1, ann, day, ann in absent, dayHours = 0, weekHours = 20, weekOvertime = 0),
            WorkCalendar(2, bob, day, bob in absent, dayHours = 0, weekHours = 0, weekOvertime = 0),
            WorkCalendar(3, cid, day, cid in absent, dayHours = 6, weekHours = 10, weekOvertime = 0), // 8 + 6 > 12
            WorkCalendar(4, dan, day, dan in absent, dayHours = 0, weekHours = 22, weekOvertime = 0),
            WorkCalendar(5, fay, day, fay in absent, dayHours = 0, weekHours = 10, weekOvertime = 0),
            WorkCalendar(6, gus, day, gus in absent, dayHours = 0, weekHours = 25, weekOvertime = 0),
        )
        val diary = listOf(
            AllocationDiary(1, fay, welding, LocalDate.of(2026, 11, 1)),
            AllocationDiary(2, gus, welding, LocalDate.of(2026, 12, 1)),
        )

        test("the allocation respects skills, absences, limits, exclusions and preferences") {
            val teams = computeTeam(shift, employees, maxGap = 5, calendar(), diary)
            teams.map { it.employee.name to it.skill.name }.toSet() shouldBe
                setOf("Ann" to "driving", "Dan" to "firstAid", "Fay" to "welding")
            // Output objects reference the very input objects; their ids were generated.
            teams.first { it.employee == ann }.employee shouldBeSameInstanceAs ann
            teams.forEach { it.shift shouldBeSameInstanceAs shift }
            teams.map { it.id }.toSet() shouldBe setOf(1, 2, 3)
        }

        test("without Fay, Gus does the welding") {
            val teams = computeTeam(shift, employees, maxGap = 5, calendar(absent = setOf(bob, fay)), diary)
            teams.first { it.skill == welding }.employee shouldBe gus
        }

        test("if_no_answerset") {
            shouldThrow<NoAllocationFound> {
                computeTeam(shift, employees, maxGap = 5, calendar(absent = setOf(bob, ann)), diary)
            }
        }
    }

    context("building modules") {
        test("a module has a name, and the default mapper unless given another") {
            AspModule().toString() shouldBe "AspModule(module)"
            AspModule().mapper shouldBeSameInstanceAs Mapper.Default
            aspModule("coloring").toString() shouldBe "AspModule(coloring)"
        }

        test("facts, and fact sources without columns or with fixed or computed ones") {
            val module = aspModule {
                facts(Atom("p", Term.of(1)), Atom("p", Term.of(2L)))
                source("mark") { listOf(Atom("mark", Term.Sym("x"))) }
                source("edge", listOf("from", "to")) { listOf(Atom("edge", Term.of(1), Term.of(2))) }
                source("load", { listOf("name", "kg") }) { listOf(Atom("load", Term.Sym("crate"), Term.of(3))) }
                +"start(X) :- edge(from: X). heavy(N) :- load(name: N, kg: K), K > 2."
            }
            kasp { module.solve().single() }.atoms.map { it.toString() }.toSet() shouldBe
                setOf("p(1)", "p(2)", "mark(x)", "edge(1,2)", "load(crate,3)", "start(1)", "heavy(crate)")
        }

        test("map inputs with object values get the value's columns") {
            val module = aspModule {
                input("home", mapOf("ann" to Address("Oslo", 150), "bob" to Address("Rome", 100)))
                +"inOslo(N) :- home(key: N, city: \"Oslo\")."
            }
            kasp { module.solve().single() }.atoms("inOslo").map { it.toString() } shouldBe listOf("inOslo(ann)")
        }

        test("named notation in choices, weak constraints and #show") {
            val module = aspModule {
                input("person", listOf(Human("ann", Gender.F, 205), Human("bob", Gender.M, 190)))
                +"""
                    {pick(N) : person(name: N, height: H), H > 195}.
                    :~ person(name: N), not pick(N). [1@1, N]
                    #show pick/1.
                """
            }
            kasp { module.solve().single() }.atoms.map { it.toString() } shouldBe listOf("pick(ann)")
        }
    }

    context("errors") {
        test("a predicate mapped from two types must keep one arity") {
            either { aspModule { input("x", listOf(Address("Oslo", 150))); input("x", listOf(Human("ann", Gender.F))) }.solve() }
                .shouldBeLeft().shouldBeInstanceOf<KaspError.ArityMismatch>().context shouldBe "conflicting mappings"
        }

        test("a head atom in named notation must give every column that is not generated") {
            either { aspModule { input("person", listOf(Human("ann", Gender.F))); +"person(name: bob)." }.solve() }
                .shouldBeLeft().shouldBeInstanceOf<KaspError.MappingError>()
                .detail shouldContain "column 'gender' must be given in the head atom"
        }

        test("parse errors carry positions") {
            val error = either { aspModule { +"p(X :- q(X)." }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.ParseError>()
            error.line shouldBe 1
        }

        test("unsafe rules are rejected") {
            either { aspModule { +"p(X) :- not q(X)." }.solve() }.shouldBeLeft().shouldBeInstanceOf<KaspError.UnsafeRule>()
        }

        test("an incoherent program has no answer sets") {
            kasp { aspModule { +"a :- not a." }.solve().toList() }.shouldBeEmpty()
        }
    }
})
