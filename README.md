# kasp

Answer Set Programming embedded in Kotlin, modelled on
[JASP: A Framework for Integrating Answer Set Programming with Java](docs/theory/4520-21842-1-PB.pdf)
(Febbraro, Leone, Grasso, Ricca — KR 2012).

JASP extends the Java *language* with `<# ... #>` blocks and needs its own compiler (Jdlvc). kasp
gets the same effect with an ordinary Kotlin library: ASP modules are values built with a DSL,
objects are mapped to facts and back by reflection, and the solver is written in Kotlin, so
nothing external (no DLV, no clingo) is needed.

```kotlin
data class Arc(val start: String, val end: String)
data class Colored(val node: String, val color: String)

val coloring: Set<Colored>? = aspModule {
    input("node", nodes)            // in=nodes::node
    input("arc", arcs)              // in=arcs::arc
    +"""
        col(X,red) | col(X,green) | col(X,blue) :- node(X).
        :- col(X,C), col(Y,C), arc(X,Y).
    """
}.first(relation<Colored>("col"))   // out=res::col; null = if_no_answerset
 .getOrElse { throw KaspException(it) }
```

Requirements: JDK 21+ (built and tested with JDK 25), Maven 3.9.

```sh
mvn verify                       # build and run all tests
java -jar target/kasp-*-cli.jar program.lp -n 0
```

## From JASP to kasp

| JASP                                              | kasp                                                              |
|---------------------------------------------------|-------------------------------------------------------------------|
| `<# in=arcs::arc out=res::col ... #>`             | `aspModule { input("arc", arcs); +"..." }`, `answer[relation<Colored>("col")]` |
| `in=V::@` (class name as predicate)               | `input(values)` / `relation<T>()`                                  |
| `<#+ (m) ... #>` module increment                 | `m += "..."` or `m.rules("...")`; nothing is solved until `solve()` |
| `<# (m) #>` run a module                          | `m.solve(): Either<KaspError, Sequence<AnswerSet>>` (lazy)         |
| `for_each_answerset { } if_no_answerset { }`      | `answers.forEachAnswerSet(ifNone = { ... }) { answer -> ... }`     |
| `${javaExpr}`                                     | Kotlin string templates; `term(value)` renders any value as a term |
| JASP-core ORM (one fact per object, `A(N)` arity) | `Mapper`: data classes ↔ facts, nested values embedded            |
| JPA `@Entity @Table @Id @OneToMany @JoinTable ...`| honoured as-is (detected by name), or kasp's `@AspPredicate @AspId @AspColumn @AspTransient @AspAssociation` |
| `generatedvalue` / ids omitted in heads           | the same: ids are generated when objects are read back            |
| named notation `person(name: X, height: H)`       | the same, checked against the mapped schemas                       |
| navigation `[e.hasSkill](E, S)`                   | the same                                                           |
| `fromTable=Connect@jdbc:...::arc`, `toTable`      | `fromTable(dataSource, "Connect", "arc")`, `fromQuery(...)`, `answer.toTable(...)` |
| Jdlvc compile-time validation                     | validation when a module is solved: parse errors, unsafe rules, arity mismatches against mappings, unknown columns and paths, all returned as `KaspError` |

## Usage

### Plain ASP

```kotlin
val answers: List<String> = Kasp.solve("a | b. c :- a.")
    .map { seq -> seq.map { it.toString() }.toList() }
    .getOrElse { throw KaspException(it) }
// the two answer sets "a c" and "b"

Kasp.solve(text, SolveOptions(models = 0, optimization = Optimization.OPTIMAL))
```

Every public entry point returns `Either<KaspError, T>` (Arrow); internally the library is
written in the `Raise<KaspError>` DSL. `KaspError` is a sealed hierarchy (`ParseError`,
`UnsafeRule`, `ArityMismatch`, `UnknownColumn`, `MappingError`, `ConversionError`,
`DatabaseError`, ...). Use `getOrElse { throw KaspException(it) }` if you prefer exceptions.

`solve` returns a lazy `Sequence<AnswerSet>`: the next answer set is searched for only when the
sequence is advanced. An `AnswerSet` exposes its shown `atoms`, its `cost` per weak-constraint
level, `"col(a,red)" in answer`, and typed views (`answer[relation]`, `answer.objects<T>("p")`).

### Modules, increments and the host environment

```kotlin
val m1 = aspModule("m1")
m1.input("people", people)
m1 += """
    inTeam(X,G) | outTeam(X,G) :- people(name: X, gender: G).
    :- #count{X : inTeam(X,G)} > 5.
"""
if (forceMixedGenders) m1 += ":- inTeam(X,G), inTeam(Y,G), X != Y."
val inTeam = m1.output<Membership>("inTeam")
m1.solve().getOrElse { throw KaspException(it) }.forEachAnswerSet { team -> use(team[inTeam]) }

for (i in 1..10) dyn += "a(${i},${i + 1})."
module.constant("limit", 3)            // #const limit = 3.
```

Inputs are mapped when the module is *solved*, not when they are declared, so a module sees
the current contents of the collections it was given.

### Object mapping

- Basic values (strings, numbers, booleans, enums, dates and times, `UUID`, `BigDecimal`, ...)
  are one term each. Strings follow JASP's `toString()` rule: kept as-is when they are a
  symbolic constant or an integer, quoted otherwise (`"rome"` → `rome`, `"New York"` →
  `"New York"`). Enum constants become lower-case symbols. Register custom types with
  `Mapper { codec(Money::class, MoneyCodec) }`.
- Any other class maps to one fact per object, one argument per property in primary-constructor
  order; nested value objects are embedded (their columns inlined, named `address.city`).
  Recursive value types are rejected, as in JASP-core.
- Classes with an id (`@Id` / `@AspId`) are *entities*: other objects refer to them by key, they
  are written to their own predicate (cascade), and their collection- or map-valued properties
  become associative predicates (`@OneToMany @JoinTable(name = "hasSkill")`,
  `@ElementCollection`, `@AspAssociation`). When objects are read back, references resolve to
  the original input objects.

```kotlin
@Entity data class Skill(@Id val name: String, val isCrucial: Boolean, val isHeavy: Boolean)
@Entity data class Employee(@Id val id: Int, val name: String,
                            @OneToMany @JoinTable(name = "hasSkill") val skills: Set<Skill>)
@Entity data class Allocation(@Id @GeneratedValue val id: Int, @ManyToOne val employee: Employee,
                              @ManyToOne val shift: Shift, @ManyToOne val skill: Skill)

teambuilding += """
    assign(employee: Em, shift: Sh, skill: Sk) | nAssign(Em,Sh,Sk) :- canBeAssigned(Em,Sh,Sk).
    canBeAssigned(Em,Sh,Sk) :- [e.hasSkill](Em,Sk), [s.neededEmp](Sh,Sk,_),
                               not absent(Em,Sh), not [s.excluded](Sh,Em).
"""
```

The id of `assign` is left out in the head, so it is filled with `generatedvalue` and generated
when `Allocation` objects are created. [`ModuleSpec`](src/test/kotlin/io/kasp/ModuleSpec.kt)
reproduces the paper's Figure 6 in full.

Navigation paths start from an input's alias (`input("employee", e, alias = "e")`) or predicate,
follow associations and references, and denote `(rootKey..., value...)`:
`[b.flights.passengers.passport](Company, Number)`.

### Databases

```kotlin
val module = aspModule {
    fromTable(dataSource, "Connect", "arc")
    +"""
        reachable(X,Y) :- arc(X,Y).
        reachable(X,Y) :- arc(X,U), reachable(U,Y).
        reaches(Y) :- reachable("Rome",Y).
    """
}
module.solve().map { it.first().toTable(dataSource, "reaches", "Reached") }
```

Tables are read each time the module is solved, and their column names give the predicate a
schema for named notation. JASP evaluates such modules inside the DBMS through DLV-DB; kasp
reads the rows into memory instead, so it works with any JDBC driver but not with tables that
do not fit in memory. SQL `NULL` becomes the symbol `null`. Note that ASP orders all symbols
after all integers, so `H > 20` holds for `H = null`; exclude nulls explicitly.

### Command line

```
usage: kasp [options] [file...]
  -n, --models N       number of answer sets to print (0 = all, default 1)
  -c, --const NAME=T   define a constant (overrides #const in the program)
  --opt-mode MODE      optimal (default), improving or ignore
  --ground             print the simplified ground program instead of solving
```

## The ASP language

ASP-Core-2 syntax plus DLV's `v` for disjunction:

- disjunctive rules (`a | b`, `a ; b`, `a v b`), constraints, classical negation (`-p`),
  default negation, choice rules with bounds and conditions (`1 { p(X) : q(X) } 2`);
- arithmetic (`+ - * / \ **`, unary minus), comparisons, intervals (`p(1..n)`), function terms,
  strings, `#inf`/`#sup`;
- aggregates `#count`, `#sum`, `#min`, `#max` in rule bodies, including assignments
  (`N = #count{...}`);
- weak constraints `:~ body. [w@l, terms]` with ASP-Core-2 semantics (a tuple is counted once),
  `#minimize` / `#maximize`;
- `#const`, `#show p/n.`, `#show.`, comments `%` and `%* ... *%`.

Restrictions: aggregates must not be involved in recursion (aggregate-stratified programs); no
`#external`, `#program`, `#include`, pools (`p(1;2)`), absolute value (`|X|`) or theory atoms.

## How it works

1. **Parsing** (`syntax`): a hand-written lexer and recursive-descent parser produce an AST.
2. **Module rewriting** (`module`): named notation and navigation atoms are rewritten into plain
   ASP using the schemas derived from the mappings; arities are validated.
3. **Grounding** (`ground`): rules are rewritten into a core language (choice rules and
   aggregates become auxiliary atoms and weight constraints), then instantiated SCC by SCC with
   semi-naive evaluation over hash indexes. Atoms that are certain are simplified away.
4. **Solving** (`solve`): a CDCL SAT solver (two watched literals, 1-UIP learning with clause
   minimisation, VSIDS, phase saving, Luby restarts, clause deletion) with native weight
   constraints runs over the Clark completion of the ground program. Unfounded-set propagation
   handles positive loops in head-cycle-free components; non-HCF disjunctive components are
   checked for minimality with a nested SAT call. Weak constraints are optimised by
   lexicographic branch and bound, and enumeration blocks previously found answer sets.
5. **Mapping** (`mapping`): facts are built from objects before grounding and objects are
   rebuilt from the answer sets on demand.

The solver is checked against a brute-force reference implementation on 1,200 random
programs ([`OracleSpec`](src/test/kotlin/io/kasp/OracleSpec.kt)), in addition to the example
based specs.

## Layout

```
src/main/kotlin/io/kasp/
  Kasp.kt, AspModule.kt, KaspError.kt   public API
  syntax/    terms, AST, lexer, parser
  ground/    core rewriting and grounder
  solve/     CDCL solver and answer set search
  mapping/   annotations, codecs, object/fact mapping
  module/    named notation, navigation, schema validation
  jdbc/      fromTable / fromQuery / toTable
  cli/       command-line front end
```
