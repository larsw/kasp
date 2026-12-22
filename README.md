# kasp

Answer Set Programming embedded in Kotlin, modelled on
[JASP: A Framework for Integrating Answer Set Programming with Java](https://cdn.aaai.org/ocs/4520/4520-21842-1-PB.pdf)
(Febbraro, Leone, Grasso, Ricca — KR 2012).

JASP extends the Java *language* with `<# ... #>` blocks and needs its own compiler (Jdlvc). kasp
gets the same effect with an ordinary Kotlin library: ASP modules are values built with a DSL,
objects are mapped to facts and back by reflection, and the solver is written in Kotlin, so
nothing external (no DLV, no clingo) is needed.

The whitepaper in [`docs/whitepaper/`](docs/whitepaper/) describes the design, the grounder and
solver, and the evaluation; `scripts/build-whitepaper.sh` builds the PDF.

```kotlin
data class Arc(val start: String, val end: String)
data class Colored(val node: String, val color: String)

val coloring: Option<Set<Colored>> = kasp {  // errors are thrown as KaspException
    aspModule {
        input("node", nodes)                // in=nodes::node
        input("arc", arcs)                  // in=arcs::arc
        +"""
            col(X,red) | col(X,green) | col(X,blue) :- node(X).
            :- col(X,C), col(Y,C), arc(X,Y).
        """
    }.first(relation<Colored>("col"))       // out=res::col; None = if_no_answerset
}
```

Requirements: JDK 21+ (built and tested with JDK 25), Maven 3.9.

```sh
mvn verify                       # build, run all tests, write <module>/target/site/jacoco/index.html
mvn verify -Dkasp.fuzz.seedOffset=7919 -Dkasp.fuzz.factor=3   # re-seed the property tests, 3x the cases
java -jar kasp/target/kasp-*-cli.jar program.lp -n 0
scripts/fuseki-demo.sh           # map coloring over RDF in an embedded Fuseki (--serve keeps it running)
scripts/benchmark.py             # time kasp, clingo and DLV2 on docs/whitepaper/bench (see --help)
scripts/build-whitepaper.sh      # docs/whitepaper/build/whitepaper.pdf (needs TeX Live with latexmk)
```

## From JASP to kasp

| JASP                                              | kasp                                                              |
|---------------------------------------------------|-------------------------------------------------------------------|
| `<# in=arcs::arc out=res::col ... #>`             | `aspModule { input("arc", arcs); +"..." }`, `answer[relation<Colored>("col")]` |
| `in=V::@` (class name as predicate)               | `input(values)` / `relation<T>()`                                  |
| `<#+ (m) ... #>` module increment                 | `m += "..."` or `m.rules("...")`; nothing is solved until `solve()` |
| `<# (m) #>` run a module                          | `m.solve(): Sequence<AnswerSet>` (lazy), inside `kasp { }` or `either { }` |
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
val answers: List<String> = kasp { Kasp.solve("a | b. c :- a.").map { it.toString() }.toList() }
// the two answer sets "a c" and "b"

val result: Either<KaspError, List<AnswerSet>> = either {
    Kasp.solve(text, SolveOptions(models = 0, optimization = Optimization.OPTIMAL)).toList()
}
```

Operations that can fail (`Kasp.parse`, `Kasp.solve`, `module.solve()`, `answer[relation]`,
`answer.objects<T>(...)`, `answer.toTable(...)`, ...) use Arrow's `Raise<KaspError>` as a context
parameter and return plain values. Call them where a `Raise<KaspError>` is in scope, and pick
how errors arrive:

- `either { ... }` gives an `Either<KaspError, T>`;
- `kasp { ... }` returns the value and throws a `KaspException` that carries the error;
- inside your own `context(_: Raise<KaspError>)` functions (or `Raise<E>` with `withError`),
  they compose without wrapping.

`KaspError` is a sealed hierarchy (`ParseError`, `UnsafeRule`, `ArityMismatch`, `UnknownColumn`,
`MappingError`, `ConversionError`, `DatabaseError`, ...); several independent errors (for
example all unsafe rules of a program) arrive together as `KaspError.Many`. The few operations
that cannot take a context (`term(value)`, `"p(a)" in answer`) throw `KaspException`.

Results that may be absent are Arrow `Option`s. `module.first(relation)` is `None` when the
module has no answer set (JASP's `if_no_answerset`) and `Some(emptySet())` for an answer set
without such atoms. A `TermCodec` decodes a term to `None` when the term does not denote a value
of its type. Callers who prefer Kotlin's nullable types write `.getOrNull()`.

`solve` returns `AnswerSets`, a lazy `Sequence<AnswerSet>`: the next answer set is searched for
only when the sequence is advanced. (It is also `AutoCloseable`, which matters only with several
solver threads; see [Parallel solving](#parallel-solving).) An `AnswerSet` exposes its shown `atoms`, its `cost` per weak-constraint
level, `"col(a,red)" in answer`, and typed views (`answer[relation]`, `answer.objects<T>("p")`).

Weak constraints (`:~`, `#minimize`, `#maximize`) are used as `SolveOptions.optimization` says:
`OPTIMAL` (the default) produces only optimal answer sets, `IMPROVING` every answer set that is
better than the one before (the last is optimal), and `IGNORE` all answer sets with their cost.
`SolveOptions.optimizationStrategy` chooses how `OPTIMAL` finds the optimum:

- `CORE_GUIDED` (the default): OLL with stratification by weight, one level after the other from
  the highest. The cost literals are assumed false; each set of them that cannot all be false (a
  core) raises the lower bound and is relaxed by a cardinality constraint, until an answer set
  meets the lower bound. The other optimal answer sets are enumerated under the same assumptions.
- `BRANCH_AND_BOUND`: every answer set found must be cheaper than the one before, until there is
  none; a second search then enumerates the answer sets of optimal cost (skipped with
  `models = 1`).

`IMPROVING` always uses branch and bound, because core-guided optimisation finds no answer set
before an optimal one. Both strategies give the same optimal costs and the same set of optimal
answer sets, possibly in a different order. Core-guided optimisation is usually much faster
(solving the minimum vertex cover with 50 nodes from the benchmarks takes 9 ms instead of 1.3 s),
but branch and bound can win when cores are large, for example on n-queens with a cost per queen.

### Parallel solving

`SolveOptions(threads = N)` (command line: `-t N`) lets the solver use N threads. The default
is 1: everything runs on the calling thread, and a program always gives the same answer sets in
the same order. With more threads, what happens depends on what is asked for:

- **One answer set** (`models = 1`): a *portfolio*. N engines search the same ground program
  with different seeds, restart policies (Luby, Glucose), initial phases and a few random
  decisions; engine 0 is the sequential search. The first to finish wins and the others are
  cancelled (they poll a flag at every conflict and decision; no thread is ever stopped from
  outside). The engines exchange their short learnt clauses (units, binary clauses and clauses
  with an LBD of at most 2) through lock-free queues.
- **The optimum** (`Optimization.OPTIMAL`): a portfolio in which core-guided engines race
  branch-and-bound engines; `optimizationStrategy` decides which kind engine 0 is. All engines
  share the best answer set found: it is the bound of the branch-and-bound engines and the upper
  bound of the core-guided ones. No clauses are exchanged here.
- **Several answer sets** (`models = 0` or more than 1, also all optimal ones once the optimum
  is known): the search space is split into disjoint *cubes* (assumptions on a few atoms that
  an aggregate counts together, such as the cells of one row in n-queens), and each thread
  enumerates one cube after the other. Every answer set lies in exactly one cube, so none is
  lost or found twice.
- `Optimization.IMPROVING` always searches on one thread.

What to expect:

- **Results.** The same *set* of answer sets and the same optimal cost as with one thread. The
  *order* of the answer sets, and which answer set a portfolio returns first, can differ from
  run to run. Use one solver thread when a run must be reproducible (grounding threads are fine,
  see below).
- **Memory.** Every engine has its own copy of the SAT problem and its own learnt clauses, so
  memory grows with the number of threads.
- **Speed.** An enumeration can be at most N times faster, and is less than that in practice,
  because the engines do not share what they learn and the cubes differ in size. A portfolio
  helps when the search is heavy-tailed (one configuration is lucky), which can be far more than
  a factor of N, and not at all when the sequential search is already fast: then the extra
  engines only cost start-up time and memory.
- **Threads.** They are daemon threads, started when the first answer set is asked for. They
  search ahead of the consumer by at most 256 answer sets, and end when the sequence is
  exhausted or `models` answer sets were produced. If you stop reading earlier, close the
  sequence, or the threads wait (until the abandoned iterator is garbage collected):

  ```kotlin
  val three = kasp { Kasp.solve(text, SolveOptions(models = 0, threads = 4)) }.use { it.take(3).toList() }
  ```

Wall-clock times of the command line on the benchmark programs (cold JVM, median of 3 runs;
a machine with 20 hardware threads, OpenJDK 25):

| Program | 1 thread | 4 threads | 8 threads |
|---|---|---|---|
| Hamiltonian cycle 14 × 14, one answer set | 0.22 s | 0.29 s | 0.30 s |
| Hamiltonian cycle 16 × 16, one answer set | 0.33 s | 0.33 s | 0.38 s |
| Hamiltonian cycle 20 × 20, one answer set | 0.23 s | 0.31 s | 0.45 s |
| 12 queens, all 14,200 answer sets | 2.91 s | 1.37 s | 1.00 s |
| Vertex cover, 50 nodes, `--opt-strategy bb` | 1.40 s | 0.14 s | |
| Vertex cover, 50 nodes, core-guided (default) | 0.14 s | 0.14 s | |

The single-thread search on the 20 × 20 grid is lucky: it needs a few hundred conflicts. The
search is heavy-tailed. With other seeds, the median over 40 runs is about 2 s (80,000
conflicts) and the slowest took about 20 s. A portfolio with 8 threads took 0.3 s to 0.9 s
(without the start of the JVM), even when its engine 0 was given one of those other seeds. The gain on the vertex cover
with branch and bound comes from the core-guided engines in the portfolio, that is, from the
strategy that is the default anyway.

Grounding uses the threads too, for rules with large joins: other threads run parts of the join,
and the calling thread adds their results to the ground program in the order of the sequential
grounder. The ground program is therefore byte for byte the same for every N (compare
`kasp --ground -t 1` and `-t 8`). `SolveOptions(groundingThreads = N)` (command line:
`--ground-threads N`) sets the grounding threads separately; by default they follow `threads`.
With `-t 1 --ground-threads 8` grounding runs on eight threads and the solver on one, so the answer
sets come in the same order as on one thread. For example,
`kasp -n 3 --ground-threads 8 -c n=20000 coloring.lp` (from `docs/whitepaper/bench`) took 1.9 s
instead of 4.2 s on a desktop with 20 cores, and printed the same three answer sets in the same
order. On a
laptop with a warm JVM, grounding the 3-coloring of 20,000 nodes takes 7.2 s on one thread and 1.4 s on
eight, 80 queens 2.3 s and 1.0 s. A transitive closure gains nothing: its time goes to numbering the
atoms, which stays sequential. Neither does a rule whose join yields an instance for nearly every
candidate, since the calling thread makes each instance a rule: such a rule stays on one thread
after a first part, or once the other threads do less of the work than the calling thread. See
[docs/parallel-grounding.md](docs/parallel-grounding.md).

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
kasp { m1.solve().forEachAnswerSet { team -> use(team[inTeam]) } }

for (i in 1..10) dyn += "a(${i},${i + 1})."
module.constant("limit", 3)            // #const limit = 3.
```

Inputs are mapped when the module is *solved*, not when they are declared, so a module sees
the current contents of the collections it was given.

### Checking module text at compile time (optional)

`kasp-check` is a plug-in for the Kotlin compiler that checks the ASP text given to modules while the
Kotlin code compiles. A syntax error, an unsafe rule or a column that the mapped class does not have then
fails the build at its line and column inside the string, instead of failing the first `solve()`. Add it to `kotlin-maven-plugin` as a dependency, in
the same version as kasp:

```xml
<plugin>
    <groupId>org.jetbrains.kotlin</groupId>
    <artifactId>kotlin-maven-plugin</artifactId>
    <version>${kotlin.version}</version>
    <!-- executions and configuration as before -->
    <dependencies>
        <dependency>
            <groupId>io.kasp</groupId>
            <artifactId>kasp-check</artifactId>
            <version>${kasp.version}</version>
        </dependency>
    </dependencies>
</plugin>
```

```
[ERROR] .../Team.kt:9:9 ASP: unsafe variable(s) Y in rule: lonely(Y) :- person(X). [KASP_UNSAFE_RULE]
```

It checks the text of `AspModule.rules`, `+=` and `+`, statement by statement, and reports only what kasp
would reject whatever else the module holds:

| Diagnostic | What |
|---|---|
| `KASP_SYNTAX` | a syntax error, at kasp's token |
| `KASP_UNSAFE_RULE` | a variable that nothing binds |
| `KASP_GROUNDING` | an aggregate without a comparison |
| `KASP_NAVIGATION` | a navigation atom in a rule head; a path that kasp cannot follow (`[e.salary]` when `Employee` has no `salary`, a transient property, a step past a basic value, a root that names no input or entity) or an atom with another arity than its path |
| `KASP_MAPPING` | an input or output whose class kasp's `Mapper` cannot map (a constructor parameter that is no property, a property type without a mapping) |
| `KASP_ARITY` | an atom with another arity than the predicate's schema; two inputs or outputs that map one predicate with two arities |
| `KASP_COLUMN` | a column that the schema does not have (`person(agee: A)`), or a head atom in named notation that leaves out a column |
| `KASP_SCHEMA` | named notation on a predicate that has no schema |
| `KASP_INCOMPLETE` (warning) | a text that ends inside a statement, string or comment |
| `KASP_CHECK_FAILED` (warning) | the plug-in could not check a text (for example a term nested hundreds deep) |

`KASP_ARITY`, `KASP_COLUMN`, `KASP_SCHEMA` and the paths of `KASP_NAVIGATION` compare the text with the
schemas that the module gets in the same function: from `input` and `output`, through the columns of the
mapped classes, and from `schema(...)`. The messages are kasp's:

```
[ERROR] .../Team.kt:12:31 ASP: predicate 'person' has no column 'agee' (columns: name, age, address.city, address.zip) [KASP_COLUMN]
```

The plug-in works the columns out from the classes as kasp's `Mapper` does (basic values, enums, embedded
values, entities and references, associations, `@AspId`, `@AspColumn`, `@AspTransient`, `@AspPredicate`
and the JPA annotations), and checks a text only against what it is sure of:

- **The module must be built in one of these forms**, which are all the plug-in follows:

  ```
  aspModule { input("arc", arcs); +"..." }       // the statements of the lambda
  aspModule { ... }.rules("...").solve()         // and calls chained on its result
  val m = aspModule { ... }                      // or val m = AspModule()
  m.input("arc", arcs); m += "..."               // and statements on m in the same block
  ```

  The `val` must hold the new module itself: the uses of `val m = aspModule { ... }.constant(...)` or
  `val m = AspModule().input(...)` are not followed.

  A statement counts if it calls the module's members directly (`input(...)`, `this.schema(...)`,
  `source(...).input(...)`, `m += "..."`, `val r = m.output<T>("p")`), or is an `if`, `when`, loop or `try`
  that holds such statements. Any other use of the module means it may get declarations the plug-in does not
  see: an alias (`val x = this`), a lambda that captures it (`run { }`, `forEach { }`, `also`, `apply`), an
  argument (also of an extension such as `fromTable`), an `if` or `try` that yields it, storing or returning
  it (a module returned by `aspModule { }` counts as passed on after its last statement, unless calls are
  chained on it that do not return it, such as `.solve()`). Then only an input made before that use counts,
  if nothing that could register the same predicate comes before it; a missing schema, an output's columns
  and those of `schema(...)` are not checked, since a later `schema` call replaces an earlier one.
- **A declaration must always be made**: one inside `if`, `when`, a loop or `try` does not count, nor one
  after a `return` out of the `aspModule { }` lambda, a use that passes the module on, or `solve`.
- **The types and predicates must be known**: a predicate in a variable, a class from a library or another
  Maven module, a Java class, a value class, a type parameter or a module with its own `Mapper` makes the
  plug-in check that predicate for syntax only.
- **Navigation paths are checked only in a module that is never passed on**, since an input added
  elsewhere can make the root an alias of another predicate. Every input whose predicate or alias is the
  root, and every input or output that maps a class to it, must be made always, with the alias a constant
  string; and all that may register the root's predicate first must map one class. A path through a class
  the plug-in does not know is not checked.

`KASP_MAPPING` needs less: an input or output of a known class, made in a module in one of the forms above
that has kasp's own `Mapper`, is reported also inside an `if` or in a module that is passed on, since
solving the module raises the error whenever the call was made.

An increment `session.add { ... }` is checked like a module that is passed on before its first statement:
the arity of an atom against the inputs and outputs the increment itself made before the text, two of them that map one
predicate with two arities, and `KASP_MAPPING`; not against what the session's module declares. It is
checked only if the session is `Kasp.session(...)` or `module.session()` of a module in one of the forms
above, held in a local `val` or called on directly, since another `Mapper` maps the increment's inputs
otherwise.

The columns of `fromTable`, `fromQuery`, `fromSparql` and `fromGraph` are not checked against schemas yet.

Text is followed through string literals, raw strings, `+`, `const val`s, and `trimIndent`, `trimMargin`,
`trim`, `trimStart` and `trimEnd`, which the plug-in applies as Kotlin does.
A statement with a template hole (`${x}`) is not checked, nor anything after a hole whose type is not a
number or `Boolean`, nor text the compiler does not know (a variable, a function result). Predicates that
nothing defines are not errors in ASP and are not reported. `Kasp.solve(text)`, `Kasp.session(text)`,
`session.add(text)` and assumptions are not checked yet.

The check is sound only under a rule kasp itself does not enforce: **each text given to `rules`, `+=` or
`+` holds whole statements.** kasp joins a module's texts with line breaks, so a statement split over two
texts still runs, but the plug-in checks the parts alone. It warns about a text that ends inside a
statement (`KASP_INCOMPLETE`), and then checks no other text in the same compilation, since a module can be
passed anywhere; that stays so if you `@Suppress("KASP_INCOMPLETE")` the warning. The exception is a module
in one of the forms above that is never passed on: its texts are still checked, unless one of them is the open
one.

What the plug-in cannot see, it cannot warn about:

- **Other compilations.** A text left open in the main sources when the tests are compiled, in another
  Maven module, or in a library goes unnoticed, and a text that continues it can get a false error such as
  `KASP_UNSAFE_RULE`, with no warning. The same goes for incremental compilation
  (`-Dkotlin.compiler.incremental=true` with Maven, the default with Gradle), which compiles only the
  changed files: a clean build can warn and succeed and the next incremental build fail. Incremental
  compilation also loses checks against schemas (but gives no false error): a mapped class that is not
  compiled again comes from the earlier build's output, which the plug-in does not read, so the texts that
  use it are checked as if its columns were unknown.
- **Template values.** A text that ends with a template (`"p(X) :- $rest"`) is taken to be whole, and a
  template value is taken to open or close no string, comment or bracket (`"person(\"$name\")."` is
  fine; a `$header` that ends in a `%` comment is not).

If you meet one of these, finish the statement in the text that starts it.

`@Suppress("KASP_UNSAFE_RULE")` (or another name from the table) on a declaration silences that kind there.
To make every finding a warning, pass an option to the compiler:

```xml
<configuration>
    <args>
        <arg>-P</arg>
        <arg>plugin:io.kasp.check:severity=warning</arg>
    </args>
</configuration>
```

The plug-in is built for the Kotlin version of its kasp release (2.5.0 for this one). Under another
Kotlin version it gives one warning and checks nothing; the build goes on, unless warnings are errors
(`-Werror`, `<arg>-Werror</arg>`). That warning has no place in the source, so `@Suppress` cannot reach it;
`<arg>plugin:io.kasp.check:versionWarning=false</arg>` (after `<arg>-P</arg>`) leaves it out.
`-Werror` also fails the build on `KASP_INCOMPLETE` and `KASP_CHECK_FAILED`, which `@Suppress` can
silence. IntelliJ does not run the plug-in while you type.

### Solving repeatedly

A *session* is a program that is solved several times, under different assumptions, and grows in
between (multi-shot solving). `module.session()` makes one from a module and `Kasp.session(text)` one
from text:

```kotlin
val session = kasp {
    aspModule {
        input("node", listOf("oslo", "voss", "bergen"))
        input("arc", listOf(Arc("oslo", "voss"), Arc("voss", "bergen")))
        +"""
            color(red; green; blue).
            { col(X,C) : color(C) } = 1 :- node(X).
            :- arc(X,Y), col(X,C), col(Y,C).
        """
    }.session()
}
val coloring: Option<Set<Colored>> = kasp {
    // One ground program and one solver for these three questions.
    val possible = listOf("red", "green", "blue").filter { color ->
        session.isSatisfiable("col(oslo,red), col(voss,$color)")
    }
    check(possible == listOf("green", "blue"))

    session.add(":- col(bergen,red).")                      // from now on
    session.add {                                           // more objects
        input("node", listOf("molde"))
        input("arc", listOf(Arc("bergen", "molde"), Arc("molde", "oslo")))
    }
    session.first(relation<Colored>("col"), "col(oslo,red), not col(voss,blue)")
}
```

- **The answer sets** of `solve` are always those of everything added so far, solved from scratch.
  There are no program parts as in clingo, and no restriction on what may be added: a new rule or fact
  can change what the old rules derive.
- **Assumptions** are ground atoms or their negations, as text or as `AtomLiteral`s, and hold for one
  call. `solve("a, not b")` gives the answer sets that contain `a` and not `b`, those of the program with
  `:- not a. :- b.` So an assumption does not derive `a`, and with weak constraints the optimum is the
  best answer set in which the assumptions hold.
- **`add`** takes effect at once. An error is raised there and leaves the session as it was. What defines
  only new predicates (constraints, queries, further layers of rules) is ground alone; anything else, such
  as a fact for a predicate that the rules use, grounds the whole program again. So put several additions
  in one `add { ... }`.
- **Nothing can be removed.** What must be switched on and off is an external atom:
  `#external closed(R) : road(R).` and `session.assign("closed(e6)", true)`. For a single call, a choice
  with an assumption does the same: `{ closed(R) } :- road(R).` with `solve("closed(e6), not closed(e18)")`.
- **`assign`** makes an external atom true, false or free (`null`: with and without it, like a choice) for all
  further calls, until it is assigned again. At first it has the value of its declaration. The answer sets
  are those of the program with that value in the declaration, so a true atom has support, unlike an
  assumed one. Nothing is ground again and the solver goes on. An atom that is not external, or that a rule
  defines, is an error. If a later addition defines the atom, the rule decides and the value has no effect.
- **Inputs are a snapshot**, unlike those of a module: collections, tables and queries are read once,
  when the session is made or when they are added, and always whole (`pushDown` has no effect).
- **Order.** The solver remembers what it has learnt, so the order of the answer sets, and which one
  comes first, can differ from `module.solve()`, which stays reproducible. The same calls in the same
  order give the same results on one thread.
- **Ask for one answer set** where one will do. Once a call asks for a second one, as `toList()` and
  `single()` do by default, the next call starts a new solver, which loses most of the gain below. For a
  yes or no question, use `session.isSatisfiable("...")`.
- **What the solver has learnt survives an `add`** if the old ground rules stay as they are and no new one
  derives an atom that they mention. That holds for constraints, for rules with new predicates and usually
  for the next time step of a planner; a new rule or fact for an atom the solver already has starts a new
  solver. The answer sets are the same either way.
- Answer sets of an earlier call stay valid after further calls and additions. A session and its
  answer sets are for one thread at a time; `SolveOptions(threads = N)` works as it does for a module.

What it gains depends on where the time goes. For 60 questions "is there an answer set with this atom?"
(warm JVM, one thread, grounding included), a session took 72 ms instead of 1.7 s on the 3-coloring of
1,000 nodes, 73 ms instead of 1.0 s on a shift roster and 76 ms instead of 1.3 s on 20 queens; 45
questions about Hamiltonian cycles on a 10 × 10 grid took 0.62 s instead of 0.75 s, since there nearly all
of it is search. With weak constraints or several threads only the ground program is kept, and every call
starts new solvers.

A series of additions with a question after each gains less: 60 constraints added one by one to the roster
took 0.14 s instead of 0.76 s, and to a 3-coloring of a random graph 0.26 s instead of 1.3 s; 60 new edges in
such a graph 0.31 s instead of 0.52 s; planning step by step in the blocks world or towers of hanoi was 1.2 to
2.7 times faster. [docs/multi-shot.md](docs/multi-shot.md) has the design and the measurements.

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
when `Allocation` objects are created. [`ModuleSpec`](kasp/src/test/kotlin/io/kasp/ModuleSpec.kt)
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
val written: Int = kasp { module.solve().first().toTable(dataSource, "reaches", "Reached") }
```

Tables are read each time the module is solved, and their column names give the predicate a
schema for named notation. JASP evaluates such modules inside the DBMS through DLV-DB; kasp
reads the rows into memory instead, so it works with any JDBC driver but not with tables that
do not fit in memory. SQL `NULL` becomes the symbol `null`. Note that ASP orders all symbols
after all integers, so `H > 20` holds for `H = null`; exclude nulls explicitly.

#### Reading only the rows the rules use

With push-down switched on (see below), database and SPARQL sources read only the rows that
some rule can use, when kasp can tell which rows those are. For every use of the relation, the constants in its argument positions
and the comparisons of an argument's variable with a constant in the same body are collected;
the source reads the rows that satisfy all conditions of at least one use:

```kotlin
fromTable(dataSource, "Emp", "emp")
+"#show rich/1. rich(X) :- emp(X, sales, S), S > 900."
// SELECT * FROM Emp WHERE ("DEPT" = ? AND ("SALARY" > ? OR "SALARY" IS NULL))
```

Facts are part of answer sets, so a relation is filtered only when dropping a fact cannot
change them. The whole relation is read when:

- it is shown: the program has no `#show`, or `#show emp/3.`;
- the object mapping reads it (an `output`, or an object input with the same predicate);
- a rule derives it (it occurs in a head), it occurs under `not` or in an aggregate, or its
  classical negation `-emp` occurs;
- one use has no condition, as in `p(X) :- emp(X, D, S).`

The rules still apply their own conditions, so a source may push any subset of them, and
pushes only what it can express exactly. SQL gets bind parameters for equalities on integer,
decimal, text and boolean columns, and orderings on integer columns (`S > 900` keeps
`NULL`, since ASP orders `null` after every number). SPARQL gets a `FILTER` for equalities
with IRIs, strings, symbols and integers. Orderings on text, dates and floats, `null`, and
columns read through a custom codec are left to the rules. If the database or endpoint
rejects the narrowed query, the plain one runs, and a warning is logged. On a 100,000-row
table, the rule above reads 990 rows and solves in about 5 ms instead of 50 ms.

Joins are pushed down as semi-joins. A use of a relation is also restricted by the positive
atoms of the same body that share a variable with it, when no rule derives their relation:
a fact can only be used if its value in the joined column is one that the partner's facts
have. kasp reads the partners first and passes their values to the source:

```kotlin
fromTable(dataSource, "Emp", "emp")
fromTable(dataSource, "Dept", "dept")
+"#show member/1. member(X) :- emp(X, D, _), dept(D, sales)."
// SELECT * FROM Dept WHERE ("NAME" = ?)        -- read first: it has a constant
// SELECT * FROM Emp WHERE ("DEPT" IN (1, 3))   -- the ids of the sales departments
```

- The partner can be another table or query (of any database), a SPARQL source, `facts`, or
  an object `input`. Sources are read after the inputs their partners come from; when two
  sources join each other, the one with more constants goes first, and the other gets its
  values.
- Negated atoms (`not dept(D, sales)`), aggregates and choice conditions never restrict a
  body atom, since the rule fires without a partner there; nor does a partner that a rule
  derives, nor the relation itself (`emp(X, M), emp(M, _, _)`).
- The values are compared as terms, as the rules compare them, not as SQL or SPARQL would:
  a `VARCHAR` `'1'` joins an `INTEGER` `1` (both are the term `1`) and `'01'` does not; SQL
  `NULL` joins `NULL` and the text `'null'` (all are `null`); under `LiteralMapping.Plain`,
  `"7"`, `"07"^^xsd:integer` and `"7"@en` all join `7`. Each value is translated like an
  equality with a constant; a value with no exact translation leaves the join to the rules.
  SQL gets `col IN (...)`, with numbers, decimals and booleans as literals (H2 looks those up
  in a hash, but compares every row with every bind parameter) and text as bind parameters;
  SPARQL gets a `FILTER` of `IN` lists and `sameTerm`, never `VALUES`, which would bind a
  variable that an `OPTIONAL` leaves unbound.
- A partner with more than 1,000 values (`joinValuesLimit`) is not pushed, which keeps
  statements short; some databases limit the length of `IN` lists.
- The values are those of the facts actually read, so a change in the data between the two
  reads cannot lose a row.

On 100,000 rows in an in-memory H2 database (`JoinPushDownMeasurement`), the semi-join reads
1,010 instead of 101,000 rows for the example above (about 17 ms instead of 108 ms), and
5,000 instead of 100,000 rows for a join with 50 values of an object input (21 ms instead of
124 ms). When every row has a partner, the same rows are read in the same time; with 40,000
partner values, over the limit, nothing is pushed. On SPARQL (`RdfJoinPushDownMeasurement`),
a semi-join pays off when the solutions travel: behind Fuseki on localhost, the same star join
reads 1,020 instead of 102,000 solutions, in 113 ms instead of 807 ms. On a local Jena dataset
it reads as few solutions but takes about as long, and a join with 50 values takes twice as
long (183 ms instead of 90 ms), because the filter is evaluated for every triple; opt such a
source out with `pushDown = false`.

Push-down is **opt-in**: switch it on for a module with `module.pushDown = true`. A source can
then opt out with `fromTable(..., pushDown = false)` (also `fromQuery`, `fromSparql`,
`fromGraph`). It pays off when the rules read a small part of a large table or graph. It has
one observable effect: a relation that the program does not show and that is not an
`output` is read back by `answerSet.objects<T>("emp")`, `answerSet[relation]` and
`module.first(relation)` as only the rows that were read (those that match a selection and
have a join partner), not the whole table. Declare the relations you read back with
`output<T>("emp")`; those are always read whole.

The answer sets, their order and their costs stay the same: facts have no variable of their
own in the search, so the facts that are not read do not change it (randomized tests compare
thousands of programs with push-down on and off, order included).

`module.selection("emp", 3)` shows what a source is told without the joins, and
`selectiveSource` lets your own sources use it; `joiningSource` is for sources that produce
only their own relation and also honour the semi-joins (`Selection.AnyOf.memberships`, a list
of `ArgumentIn` per alternative). These, with `Selection`, `ArgumentCondition`, `pushable`
and `joinValuesLimit`, are marked `@KaspInternalApi`: they are not stable, may change in any
release, and need `@OptIn(KaspInternalApi::class)` or the compiler argument
`-opt-in=io.kasp.KaspInternalApi`.

### RDF and SPARQL

The `kasp-rdf` module (`io.kasp:kasp-rdf`, built on Apache Jena 6) does for RDF what the JDBC
support does for tables. The core `kasp` artifact stays free of Jena.

```kotlin
val store = RdfStore("http://localhost:3030/ds")      // a Fuseki dataset; or RdfStore(jenaDataset)
val module = aspModule {
    fromSparql(store, """
        PREFIX foaf: <http://xmlns.com/foaf/0.1/>
        SELECT ?person ?age WHERE { ?person foaf:age ?age FILTER(?age >= ?min) }
    """, "age", mapOf("min" to 18))                    // parameters are substituted, not spliced
    fromGraph(store)                                   // every triple as triple(S, P, O)
    +"""
        knows(X, Y) :- triple(X, iri("http://xmlns.com/foaf/0.1/knows"), Y).
        reaches(X, Y) :- knows(X, Y).
        reaches(X, Z) :- reaches(X, Y), knows(Y, Z).
        adult(P) :- age(person: P).
    """
}
kasp {
    val answer = module.solve().first()
    answer.toGraph(store, "reaches", property = "http://example.org/reaches",
                   graph = "http://example.org/derived")   // one SPARQL update: all or nothing
}
```

- `fromSparql` maps the solutions of a `SELECT` query to facts, one argument per projected
  variable; the variable names are the columns for named notation. `fromGraph` reads the
  default graph or a named graph as `triple(S, P, O)` with the columns `s`, `p`, `o`.
- An IRI becomes `iri("http://...")`, so it never collides with a string; `java.net.URI`
  properties of mapped classes use the same form, so RDF data joins with objects. A blank
  node becomes `bnode("label")` and an RDF 1.2 triple term `triple(S, P, O)`.
- By default, literals follow the JDBC conventions: integers become numbers (whole
  `xsd:decimal` values too), booleans `true`/`false`, strings a symbol or a quoted string as in
  the object mapping (language tags are dropped), and every other literal its lexical form. An unbound
  `OPTIONAL` variable becomes `null`.
- `toGraph` writes atoms of arity 3 as triples, or `p(S, O)` and `p(S)` with a given
  `property` as `S property O` and `S property true`. Numbers become `xsd:integer`,
  `true`/`false` `xsd:boolean`, `lang(...)` and `typed(...)` terms (below) the literals they
  stand for, and other values string literals.
- `literals = LiteralMapping.Exact` on `fromSparql` or `fromGraph` keeps datatypes and
  language tags, so that a graph read and written back with `toGraph` is the same graph, and
  rules can use the language or the datatype. The default, `LiteralMapping.Plain`, is the
  mapping above.

  | RDF literal                                   | ASP term with `LiteralMapping.Exact`                         |
  |-----------------------------------------------|--------------------------------------------------------------|
  | `"chat"@fr`, `"قط"@ar--rtl`                   | `lang("chat", "fr")`, `lang("قط", "ar", "rtl")`              |
  | `"chat"`, `"le chat"`, `"42"` (`xsd:string`)  | `chat`, `"le chat"`, `"42"` (a symbol only if it is one, and never `true`, `false` or `null`) |
  | `42` (canonical `xsd:integer` in a `Long`)    | `42`                                                         |
  | `true`, `false` (`xsd:boolean`)               | `true`, `false`                                              |
  | anything else, e.g. `"2.5"^^xsd:decimal`, `"007"^^xsd:integer`, `"5"^^xsd:int` | `typed("2.5", iri("http://www.w3.org/2001/XMLSchema#decimal"))`, ... |

  Two literals give the same term exactly when they are the same RDF term. `toGraph` writes
  `lang` and `typed` terms whichever mapping read them, and `typed` also takes a number,
  so rules can build literals:

  ```kotlin
  val module = aspModule {
      fromGraph(store, literals = LiteralMapping.Exact)
      +"""
          french(S, T) :- triple(S, iri("http://www.w3.org/2000/01/rdf-schema#label"), lang(T, "fr")).
          born(S, D)   :- triple(S, iri("http://example.org/born"), typed(D, iri("http://www.w3.org/2001/XMLSchema#date"))).
          legs(S, typed(N, iri("http://www.w3.org/2001/XMLSchema#int"))) :- animal(S, N).
      """
  }
  ```

  `lang` and `typed` constants that rules require are pushed down as `sameTerm` filters.
  Before 0.4.0, `toGraph` wrote a term such as `lang("chat", "fr")` as the string literal
  `"lang(\"chat\",\"fr\")"`; it now writes `"chat"@fr`. A `lang(...)` or `typed(...)` term
  with an invalid shape raises a `ConversionError`: an empty or malformed language tag, a base
  direction other than `"ltr"` or `"rtl"`, or `typed` with `rdf:langString` or
  `rdf:dirLangString`. Other terms of those names, such as `lang(1, "fr")` or
  `typed("x")`, are written as strings.
  `toGraph` writes every literal in its explicit form (`"lex"^^<datatype>`, `"text"@tag`),
  so a remote endpoint stores the same literal a local dataset does, including ill-formed
  lexical forms such as `"1."^^xsd:decimal`.
- When the relation is hidden from answer sets, `fromSparql` and `fromGraph` read only the
  solutions the rules can use, as database sources do: `triple(S, iri("...knows"), O)` under
  `#show reaches/2.` adds `FILTER(sameTerm(?p, <...knows>))` to the query, and a join with
  another relation adds a filter on the values that relation has.
- Query errors, HTTP failures and refused updates are `KaspError.DatabaseError` values.

`scripts/fuseki-demo.sh` starts an embedded Fuseki with the countries of South America, lets
kasp color the map with as little yellow as possible, writes the coloring back into a named
graph, and prints it; with `--serve` the server stays up on `http://localhost:3030/geo`. The
integration tests (`kasp-rdf/src/test/kotlin/io/kasp/rdf`) run against an embedded Fuseki on
a free port.

### Command line

```
usage: kasp [options] [file...]
  -n, --models N       number of answer sets to print (0 = all, default 1)
  -c, --const NAME=T   define a constant (overrides #const in the program)
  --opt-mode MODE      optimal (default), improving or ignore
  --opt-strategy S     how the optimum is found: core (core-guided, default) or
                       bb (branch and bound); improving always uses bb
  -t, --threads N      threads (default 1); see "Parallel solving"
  --ground-threads N   grounding threads (default: as many as -t)
  --stats              write solver statistics to standard error after solving
  --ground             print the simplified ground program instead of solving
```

`--stats` prints one `name: value` line per statistic to standard error (standard output is
unchanged): grounding and solving time, ground atoms and rules, SAT variables and clauses,
conflicts, decisions, restarts, learnt clauses, unfounded-set checks and loop nogoods.
From the API, pass a `SolveMonitor` in `SolveOptions(monitor = ...)` and read
`monitor.statistics()` (an Arrow `Option<SolveStatistics>`, absent before solving starts) at
any time, also while consuming the lazy sequence. Solving time covers the translation to SAT
and every search call, not the time the consumer spends between answer sets. With several
threads the statistics also show the thread count and, for a portfolio, the engine that won
(`portfolio winner: engine 3 (glucose restarts, seed 3, 0.02 random decisions)`); the counters
are sums over all engines, and the solving time is the time the consumer waited for them.

### Faster start-up (optional)

On JDK 25 the CLI can start from an AOT cache. In the measurements for issue #3 (OpenJDK 25.0.5.1), a single fact took 114 ms without the cache and 33 ms with it. A later run through `scripts/kasp` on another machine measured about 310 ms and 115 ms (roughly 2.7 times faster), so expect the gain to vary.

```sh
mvn package                      # builds kasp/target/kasp-*-cli.jar
scripts/build-aot-cache.sh       # trains kasp/target/kasp.aot (about 18 MiB); takes an output path
scripts/kasp program.lp          # uses the cache if it exists, otherwise plain java -jar
```

The cache works only with the exact JDK build and jar it was made with, so rebuild it after either changes. kasp targets Java 21, so the cache stays optional. `scripts/kasp` reads `$KASP_AOT_CACHE` if you keep the cache elsewhere.

The CLI can also be compiled into a native executable, which needs no JVM to run. Building it takes GraalVM for JDK 25 (`$GRAALVM_HOME`, or `native-image` on the `PATH`), a C compiler and the zlib headers; a plain `mvn` build is not affected.

```sh
mvn package                      # builds kasp/target/kasp-*-cli.jar
scripts/build-native-image.sh    # writes kasp/target/kasp-native; takes an output path, then native-image options
kasp/target/kasp-native program.lp
```

The executable holds the code of the jar it was built from, so rebuild it after the jar changes; `scripts/kasp` does not use it. It differs from `java -jar` in these ways:

- It uses the serial garbage collector, and its heap may grow to 80% of the machine's memory (the JVM's default is 25%).
- It takes JVM-style arguments such as `-Xmx2g`, `-XX:...` and `-D...` for itself wherever they appear on the command line.
- It reads and writes UTF-8 also in a `C` or `POSIX` locale.
- The stack of its main thread follows `ulimit -s`, so it can accept more deeply nested terms.
- On x86-64 it needs a CPU of the x86-64-v3 level (with AVX2), unless built with another `-march`.

## Examples

[`examples/`](examples) has twenty classic problems as ASP programs, each an encoding (`name.lp`) and, for
most, an instance (`name.instance.lp`): clique, independent set, vertex cover, dominating set, graph coloring
and chromatic number, knapsack, subset sum, equal sum partition, bin packing, numerical 3-dimensional matching,
sudoku, n queens, travelling salesman, SAT and MaxSAT, maximum flow, Ramsey graphs, wolf-goat-cabbage,
family relations (`family.lp`), prime numbers (`primes.lp`) and perfect numbers. Problems without an
instance file take their size from a constant (`-c n=6`). Files are concatenated, so a problem runs as

```sh
scripts/kasp -n 0 examples/clique.lp examples/clique.instance.lp
scripts/kasp -n 0 -c b=2 examples/sudoku.lp        # all 288 filled 4 by 4 boards
scripts/kasp -n 0 -c n=6 examples/n_queens.lp      # the 4 solutions on a 6 by 6 board
```

[`ExamplesSpec`](kasp/src/test/kotlin/io/kasp/ExamplesSpec.kt) runs every example and compares its answer
sets with a brute force search over the instance's facts.

## The ASP language

ASP-Core-2 syntax plus DLV's `v` for disjunction:

- disjunctive rules (`a | b`, `a ; b`, `a v b`), constraints, classical negation (`-p`),
  default negation, choice rules with bounds and conditions (`1 { p(X) : q(X) } 2`);
- arithmetic (`+ - * / \ **`, unary minus, absolute value `|X|`), comparisons, intervals
  (`1..n`, see below), function terms, strings, `#inf`/`#sup`. An absolute value may also be a choice
  bound (`|N| { a ; b } |N+1|`): a `|` where a term starts (at the start of a head, after an
  operator, `(`, `,` or an opening `|`) opens an absolute value, and the bar of a disjunctive head
  is one that follows a complete atom (`a | b`);
- safe rules: each variable is bound by a positive literal in which it is not inside arithmetic
  (`d(X)`, `d(f(X))`), by an equality `X = t` whose other side is bound (`X = Y+1`, `X = 1..n`), or
  by an aggregate assignment `X = #count{...}` whose elements do not contain X. Like gringo, kasp
  solves a sum or difference whose only variable is X for X: `d(X-1)`, `d(f(X+1))`, `Y = X+1`,
  `X+1 = Y+2`, `X-1 = #count{...}` and the pool `d(X;X+1)` bind X (a value that is not an integer
  gives no X). Of several such occurrences of X, one binds it and the others are tests, as in
  gringo (`d(X+1), d(X+2)` looks `d(X+2)` up). gringo solves more (`d(X*2)`, `d(-X)`, but not
  `d(|X|)`); kasp rejects such rules with `unsafe variable(s) X in rule: ...`, and says what binds a
  variable when the unsafe one occurs in arithmetic or in the elements of an aggregate compared
  with it by `=`. Before 0.4.0, kasp accepted rules like
  `p(X) :- d(X-1), X = #count{ a : q(X) }.` only by taking the aggregate for an assignment of X,
  wrongly, since X occurs in its elements (#26); now `d(X-1)` binds X;
- comparisons, `#min` and `#max` order all ground terms as ASP-Core-2 and clingo do: `#inf`, integers,
  constants, strings, function terms and tuples (by arity, then name, then arguments), `#sup`. So
  `#max{ 7; a; "a"; f(1) }` is `f(1)`, an empty `#max` is `#inf` and an empty `#min` is `#sup`;
  `#sum` skips tuples whose first term is not an integer. Before 0.4.0, `#min` and `#max` skipped them
  too and could not be compared with such terms, and strings came after function terms (#28);
- aggregates `#count`, `#sum`, `#min`, `#max` in rule bodies, including assignments
  (`N = #count{...}`); as with gringo, a variable of the comparison that also occurs in the
  elements is global there and not assigned: another literal binds it, and each of its values has
  the elements of its own (`p(X) :- d(X), X = #count{ Y : q(X,Y) }.`; without `d(X)` the rule is
  unsafe). The comparison on one side may use the variable that the other side assigns
  (`X = #count{...} < 2*X`); such a rule assigns X from every value the aggregate may take before
  a later literal restricts it, so the limits below apply even if the other guard is tight. Of several aggregates that could assign a variable, the first in the body whose other
  variables are bound does, recursive or not. kasp grounds an assignment once per value the
  aggregate may take: at most 100,000 for `#sum`, and 10,000 for `#count`, `#min` and `#max`
  (each value has a ground rule with all the elements); beyond that grounding stops with
  `too many possible values for #count assignment`. So does a
  recursive assignment whose values grow without end, such as
  `{ r(X) } :- X = #count{ A : r(A) }.` (gringo does not stop on it). Aggregates may also be
  recursive (`a :- 2 <= #count{ X : p(X) }.` where `p` depends on `a`), with clingo's semantics
  (Ferraris'): a recursive aggregate must be convex, i.e. `#count`, or `#sum` with non-negative
  weights, or `#min`/`#max`, compared with `<`, `<=`, `=`, `>=` or `>` (for convex aggregates the
  common semantics agree). Its monotone part (`>=`, `>`; `<=`, `<` for
  `#min`) needs support, as a positive literal does, and its antimonotone part only needs to hold,
  as a negative literal does. `!=` is convex, and accepted, when its value is at an end of the
  aggregate's range or cannot be reached: the range goes from the value with the elements whose
  conditions are certain to the value with all elements, so `#count{...} != 0` with no certain
  element is `#count{...} > 0`, `!= n` with n distinct tuples is `< n`, and `#sum{ 1 : q; 3 : p }
  != 2` always holds. An aggregate is recursive in a ground rule when a positive atom of its
  elements depends positively on the rule's head atom, through the ground rules (any of them,
  whatever aggregates they have; the elements of a negated aggregate, like a negative literal, are
  no positive dependency): so `reach(Y) :- d(Y), #count{ X : reach(X), e(X), X < Y } != 0.` is not
  recursive at all, and an aggregate that is not recursive may have any comparison and weights.
  Recursion through a positive aggregate with another `!=` (a value strictly inside the range that
  some subset of the elements reaches) or with a negative `#sum` weight is an error;
- variables that occur in a body literal, the head atoms of a rule or disjunction, the weight, level or
  terms of a weak constraint, or a bound of a choice or aggregate are global to the rule; a variable that occurs only in elements of choices and
  aggregates is local to each element, with its condition. So `Y` is two variables in
  `{ p(Y) : q(Y) } :- #count{ Y : r(Y) } >= 1.`, which means `{ p(Y) : q(Y) } :- #count{ Z : r(Z) } >= 1.`
  clingo does the same, except when the choice has one element (after pools are expanded) and no bounds: clingo 5.6.2 and 5.8.3
  then move the element's condition to the body first, which makes its variables global. They read
  this rule as `{ p(Y) } :- q(Y), #count{ Y : r(Y) } >= 1.`, but `0 { p(Y) : q(Y) } :- ...` as kasp
  does (and accept `{ p(Y) : q(Y) } :- not r(Y).`, which is unsafe in kasp, and in clingo with the `0`);
- choice bounds count every element whose condition holds, as in ASP-Core-2. clingo 5.6.2 can
  leave an element out of the count when its condition depends on a head atom of the same rule:
  `2 { s(2) : p(1); p(1) }.` has the answer set `{p(1), s(2)}` in kasp and none in clingo;
- weak constraints `:~ body. [w@l, terms]` with ASP-Core-2 semantics (a tuple is counted once),
  `#minimize` / `#maximize`;
- pools (`p(1;2)`, `p(1,2;3)`, `f(a;b)`), expanded as gringo does: a rule stands for one rule per
  combination of the alternatives of its head atoms and body literals (so a pool in a fact gives
  several facts, and a pool in a body literal, negated or not, a disjunction of bodies), and an
  element of a choice or aggregate stands for one element per combination;
- intervals (`p(1..n)`) in every position, with gringo's reading: an interval stands for its values
  as a pool does for its alternatives, and an empty one for none. A choice or aggregate element with
  an interval (in its atom, terms or condition) stands for one element per value: `{p : q(1..2)}` is
  `{p : q(1); p : q(2)}`. Anywhere else (heads, body literals, the bounds of choices and aggregates,
  weights) the rule stands for one rule per value: `a :- q(1..2).` and `a :- not q(1..2).` hold if one
  of the literals does, `a :- 1 != 1..2.` holds, `p(1..2) | q.` is the two rules `p(1) | q.` and
  `p(2) | q.`, and `{a; b} = 1..2.` is unsatisfiable. The bounds of an interval may have variables,
  which another literal binds (`p(X) :- q(X), r(1..X).`). Before 0.4.0, intervals in body
  literals were an error, and others were misread without a message (#30): those in the conditions
  and terms of elements, in weights and in comparisons other than `=` had no value, `1 {p(1..2)} 1.`
  was unsatisfiable, and `p(1..2) | q.` was the one rule `p(1) | p(2) | q.`;
- arithmetic is undefined for a division by zero or an operand that is not an integer. As in gringo,
  an undefined term drops the element of a choice, aggregate or `#minimize` that it is in; anywhere
  else (heads, body literals, the bounds of choices and aggregates, weak constraints, `#external`)
  it drops the whole instance of the rule. So `a(X) | b(X/0) :- d(X).` derives nothing,
  `{ a(X) ; b(X/0) } :- d(X).` chooses `a(X)`, and `{ a ; b } X/0 :- d(X).` chooses nothing.
  Before 0.4.0, only the undefined atom of a disjunction was dropped, so the first rule
  derived `a(X)`, and a choice whose bound was undefined was a choice without that bound (#33).
  Unlike in gringo, `-X` is undefined if X is a constant or function term (gringo gives `-c` for `c`),
  so is a power with a negative exponent (gringo gives 0, for a base other than 0), and a weight or
  level that has a value but not an integer is an error (gringo drops the instance);
- `#include "file".`, resolved relative to the including file (or the working directory for
  standard input); each file is read once, so a file included again, or a cycle of includes, is
  skipped as with clingo. Files are read as UTF-8, malformed bytes becoming replacement
  characters, whether given on the command line or included. Grounding errors quote the rule but
  do not name its file. The command line reads files; the library rejects `#include` unless it
  is given an `IncludeResolver` (`Kasp.parse(text, includes = IncludeResolver.FILES)`, or one of
  your own);
- `#program base.` (accepted and ignored: kasp grounds only the base part, so other program parts
  are an error);
- `#external p(X) : body. [value]`: only a session can assign the truth value of an external atom
  (see [Solving repeatedly](#solving-repeatedly)). Everywhere else, and in a session until then, it
  keeps the value given in the text, as with the clingo command line: `false`
  (the default) and `release` make it false, `[true]` true and `[free]` a choice. As in clingo, the
  body only selects the instances: an instance whose body is not false is external, whatever the
  body's truth in an answer set; external atoms are in the domain of their predicate whatever
  their value. An atom that a ground rule defines is not external, and its value is dropped: a rule
  (fact, normal, disjunctive or choice rule) defines the atoms of its head that are not in its
  body, unless gringo or clasp drop it (its body is false, or contradictory as in `a, not a`, or
  it is a tautology with a head atom in its positive body, or it is a disjunction with a true
  atom). So in `#external q(X) : d(X). [true] q(1) :- r. {r}. d(1..2).`, `q(1)` is an ordinary
  atom and `q(2)` is true. A tautology such as `a :- a.` leaves `#external a. [free]` free, but a
  longer loop (`a :- b. b :- a.`), or one through an aggregate, defines `a`, which is then false if
  nothing else supports it. The body of a choice counts as an atom of its own, as in gringo's
  output, if the choice has a bound, or several elements of which one has a condition or an
  interval: `{a} :- a.` and `{a; b} :- a.` are tautologies for `a`, but `0 {a} :- a.` and
  `{a; b : c} :- a.` are loops and define it (#34; before 0.4.0 they did not). They do not if the
  bounds can never hold (`2 {a} :- a.`, which gringo writes as a constraint), or an aggregate in the
  body cannot. kasp checks this only for choices with the atom, or a contradiction, in the body: with
  another body (`2 {a} :- b.`) the choice defines `a` in kasp and not in clingo, and `a` also counts
  as an atom that may be true, for other bodies and conditions. Two more differences: gringo makes a
  condition with several literals in the ground program an atom of its own too, and kasp does not, so
  an external atom in its own condition (`{a : a, c; b}.`) keeps its value in kasp only; and clasp
  drops a rule whose body a constraint makes false (`a :- c. :- c.`), and in kasp it defines `a`.
  Whether a body is false is decided with the well-founded model of the
  ground program (external atoms unknown); gringo decides it from what it knows while grounding,
  so in rare programs (a negative literal in a recursive component, or a disjunction gringo writes
  before it derives one of its atoms) clingo keeps or drops a different rule. When several
  declarations select an atom, the first one (in program order) gives its value, and any
  `release` makes it false; clingo resolves conflicting values in its grounding order. kasp also
  leaves out a rule instance when it can tell while grounding that an aggregate in its body can
  never hold, and such an instance does not define its head: in
  `#external a. [true] a :- 1 = #count{1 : b; 2 : b} > 1. {b}.` kasp makes `a` true, and clingo
  does not. This affects only external atoms given `[true]` or `[free]`, or assigned
  such a value (#29);
- `#const` (one value: a pool such as `#const n = (1;2).` is an error, as in clingo), `#show p/n.`,
  `#show.`, comments `%` and `%* ... *%`.

Restrictions: no recursion (in the ground rules) through non-convex aggregates, no program parts
other than `base` and no theory atoms (`&a { ... }`).

## How it works

1. **Parsing** (`syntax`): a hand-written lexer and recursive-descent parser produce an AST.
2. **Module rewriting** (`module`): named notation and navigation atoms are rewritten into plain
   ASP using the schemas derived from the mappings; arities are validated.
3. **Grounding** (`ground`): rules are rewritten into a core language (choice rules and
   aggregates become auxiliary atoms and weight constraints), then instantiated SCC by SCC with
   semi-naive evaluation over hash indexes. Atoms that are certain are simplified away. Rules
   with recursive aggregates are grounded once their SCC is complete (until then their instances,
   found semi-naively too, only make their heads possible); the instances of those with positive
   recursive aggregates are then probed for the dependencies between ground atoms (the others
   are emitted first, and their dependencies read from their ground rules), and the monotone
   part of an aggregate that is recursive
   in its ground rule becomes auxiliary atoms defined by positive rules (a sequential counter), so
   that the solver's unfounded-set checks see loops through it.
4. **Solving** (`solve`): a CDCL SAT solver (two watched literals, 1-UIP learning with clause
   minimisation, VSIDS, phase saving, Luby restarts, clause deletion) with native weight
   constraints runs over the Clark completion of the ground program; literals that are true at
   decision level 0 (such as atoms a constraint forces) are left out of the rule bodies.
   Unfounded-set propagation handles positive loops in head-cycle-free components with source
   pointers, as in smodels and clasp: every atom keeps a supporting rule, only the atoms that
   lose theirs are checked again, and an unfounded set yields one loop nogood (when one of its
   atoms is true) or makes its atoms false. Non-HCF disjunctive components are
   checked for minimality with a nested SAT call. Weak constraints are optimised level by level
   with core-guided OLL over solving under assumptions (MiniSat's `analyzeFinal` yields the
   cores, native weight constraints relax them), or by lexicographic branch and bound.
   Enumeration blocks previously found answer sets. With several threads, a portfolio of
   engines searches for one answer set or the optimum, and an enumeration is split into
   disjoint cubes (see [Parallel solving](#parallel-solving)).
5. **Mapping** (`mapping`): facts are built from objects before grounding and objects are
   rebuilt from the answer sets on demand.

The solver is checked against a brute-force reference implementation on 1,200 random
programs, and both optimization strategies on 1,500 random programs with weak constraints
([`OracleSpec`](kasp/src/test/kotlin/io/kasp/OracleSpec.kt)), in addition to the example
based specs. The same oracle checks the answer sets and optimal costs found with four threads.
Aggregates in recursion are checked against a brute-force implementation of Ferraris' semantics
(programs as propositional formulas, the reduct, minimal models) on 1,900 random programs.

## Layout

```
kasp/src/main/kotlin/io/kasp/        the library (io.kasp:kasp)
  Kasp.kt, AspModule.kt, KaspError.kt   public API
  syntax/    terms, AST, lexer, parser
  ground/    core rewriting and grounder
  solve/     CDCL solver and answer set search
  mapping/   annotations, codecs, object/fact mapping
  module/    named notation, navigation, schema validation, push-down analysis
  jdbc/      fromTable / fromQuery / toTable, SQL push-down
  cli/       command-line front end
kasp-rdf/src/main/kotlin/io/kasp/rdf/   RDF via SPARQL on Apache Jena (io.kasp:kasp-rdf)
kasp-rdf/src/test/kotlin/io/kasp/rdf/   Fuseki integration tests; demo/ the map-coloring demo
kasp-check/src/main/kotlin/io/kasp/check/   compile-time check of module text (io.kasp:kasp-check):
                                            checks in io.kasp.check, the compiler plug-in in fir/
docs/
  compile-time-check.md   design of kasp-check
  whitepaper/        whitepaper source (LaTeX) and benchmark programs (bench/)
scripts/             benchmark, Fuseki demo, and whitepaper build
```

## License

kasp is licensed under the [Apache License 2.0](LICENSE).
