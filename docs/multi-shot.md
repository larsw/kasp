# Multi-shot solving

Design and measurements for issue #17: solve a program, add rules or facts, and solve again without
starting over. All four stages are implemented (`AspSession`; see [Stage 1 as
implemented](#stage-1-as-implemented), [Stages 2 and 3 as implemented](#stages-2-and-3-as-implemented) and
[Stage 4 as implemented](#stage-4-as-implemented) for what differs from the first version of this design).
Unless stated otherwise, the numbers come from a prototype outside the repository, made before the implementation.

In short: a *session* holds a program that only grows. After every `add` its answer sets are exactly those
of the whole program solved from scratch, whatever was added. kasp gets there by keeping state only when a
check on the ground program shows that it is still valid, and by starting over otherwise. So no program is
rejected and no module property is needed; what was added only decides how fast the next solve is.

- Most of the gain comes from keeping the **solver engine** between calls: 1.3 to 14 times faster for a
  series of queries on one program, 1.1 to 3.9 times for a series of additions. Keeping only the ground
  program gives 1.1 to 3.0 times.
- The learnt clauses, which the issue is named after, are the smaller part of that. The translation that is
  not repeated and the kept activities and phases matter more.
- **Full incremental grounding is not worth it.** It has to undo most of what the grounder simplifies, and
  in the planning runs measured it could at best have made a session 1.1 to 1.9 times faster. A much smaller
  step, grounding only the new statements when they define only new predicates, covers constraints and
  queries, and makes a series of added constraints 5 to 6 times faster than today.

## What users get

A session is made from a module or from text:

```kotlin
val session = kasp {
    aspModule {
        input("node", nodes)
        input("arc", arcs)
        +"""
            color(red;green;blue).
            { col(X,C) : color(C) } = 1 :- node(X).
            :- arc(X,Y), col(X,C), col(Y,C).
        """
    }.session()
}

kasp {
    // One ground program and one engine for all of these queries.
    val possible = nodes.associateWith { n ->
        colors.filter { c -> session.solve("col(${term(n)},$c)").any() }
    }
    session.add(":- col(oslo,red).")                              // from now on
    session.add { input("arc", listOf(Arc("oslo", "bergen"))) }   // more objects
    val some = session.first(relation<Colored>("col"), "col(bergen,red), not col(oslo,blue)")
}
```

Planning with a growing horizon. The goal is an assumption, because it must not hold for good at step `t`:

```kotlin
val plan = kasp {
    val session = blocksWorld.session()
    (1..maxSteps).firstNotNullOfOrNull { t ->
        session.add("time($t).")
        session.solve("solved($t)").firstOrNull()
    }
}
```

The API, all of it new (`session` is a member of `AspModule` and of `Kasp`):

```kotlin
context(_: Raise<KaspError>) fun AspModule.session(options: SolveOptions = SolveOptions()): AspSession
context(_: Raise<KaspError>) fun Kasp.session(text: String, options: SolveOptions = SolveOptions()): AspSession

class AspSession {
    context(_: Raise<KaspError>) fun add(rules: String)
    context(_: Raise<KaspError>) fun add(increment: AspModule.() -> Unit)
    context(_: Raise<KaspError>) fun solve(assuming: String = "", options: SolveOptions = ...): AnswerSets
    context(_: Raise<KaspError>) fun solve(assuming: Collection<AtomLiteral>, options: SolveOptions = ...): AnswerSets
    context(_: Raise<KaspError>) fun assign(atom: String, value: Boolean?)
    context(_: Raise<KaspError>) fun assign(atom: Atom, value: Boolean?)
    context(_: Raise<KaspError>) fun <T : Any> first(relation: Relation<T>, assuming: String = "", options: SolveOptions = ...): Option<Set<T>>
}
```

- **Assumptions** are ground literals, written as a rule body or given as `AtomLiteral`s. They hold for one
  call. `solve("a, not b")` gives the answer sets that contain `a` and not `b`, those of the program with
  `:- not a. :- b.` An assumption is not a fact: it does not support `a`. An atom that no rule can derive
  gives no answer set if it is assumed true, and changes nothing if it is assumed false (as in clingo).
  With weak constraints, the optimum is the best answer set in which the assumptions hold.
- **`add`** is a module increment that also takes effect: the session parses, checks and grounds at once,
  and an error leaves the session as it was. Several additions in one `add { ... }` are grounded once.
- **`assign`** gives an `#external` atom the value true, false or free (`null`) until it is assigned again;
  see [Stage 4 as implemented](#stage-4-as-implemented).
- **There is no `remove`.** What must be switched off again is an external atom, or a choice atom with an
  assumption: `{ off(P,D) } :- person(P), day(D).` and `solve("off(3,7), not off(4,7)")`.

How this relates to what is there:

| | in a session |
|---|---|
| `AspModule` increments (`m += ...`) | `module.session()` copies the module. Later changes to the module do not reach the session, nor the other way round. |
| object mapping | Inputs are mapped once, when the session first sees them. The identity map of the entities grows with each `add`, so references in answer sets resolve to objects from any increment. Named notation works in `add` and in assumptions (there with all columns), against the schemas of all inputs so far. Navigation works in `add` only. |
| database and SPARQL sources | Read once and whole, their columns included; `pushDown` has no effect in a session. |
| `#const`, `#include` | As if all the text had been given at once: a `#const` in an `add` also applies to the old rules, and constants are replaced in assumptions given as text. `#include` is an error, as in a module. |
| `SolveOptions` | `models`, `optimization`, `optimizationStrategy`, `threads` and `monitor` may differ for each `solve`; those given to `session` are the defaults. `constants` and `groundingThreads` belong to the session; other `constants` or `groundingThreads` in a `solve` are an `IllegalArgumentException`. |
| `threads` > 1 | Each run starts new engines, as today, on the kept ground program. |
| weak constraints | The ground program is kept, each solve starts a new engine (see [Optimization](#optimization)). |
| statistics | A monitor observes one `solve`. The search counters are those of that call, sizes are those of the engine now, and the grounding time is what the session has spent since the previous `solve`. |
| order | The same *set* of answer sets as from scratch. The order, and which one comes first, can differ, because the engine remembers. The same calls in the same order give the same results on one thread. |
| old `AnswerSets` | Stay valid after further `add` and `solve` calls. They belong to the program at the time of their `solve`. |

A session is not thread-safe, and its answer sets share its engine, so a session and its answer sets are for
one thread at a time.

**Unchanged for existing callers.** `Kasp.solve`, `AspModule.solve` and the command line keep their code
path, ground program, numbering and order of answer sets. The session only adds classes and functions, so
the 0.3.0 and 0.4.0 JVM signatures stay as they are. `SolveStatistics` gets no new field (it is a data class,
so a field would change its constructor and `copy`).

## Where the time goes today

One solve in a warm JVM, first answer set, median of 5 to 7 runs:

| | parse, rewrite, ground | translate to SAT | search | total |
|---|---:|---:|---:|---:|
| coloring n=1000 | 23 ms | 13 ms | 3 ms | 39 ms |
| coloring n=5000 | 374 ms | 44 ms | 21 ms | 440 ms |
| queens n=20 | 15 ms | 10 ms | 2 ms | 27 ms |
| queens n=40 | 162 ms | 133 ms | 8 ms | 303 ms |
| roster, 20 people, 14 days | 10 ms | 13 ms | 12 ms | 34 ms |
| blocks world, 8 blocks, 10 steps | 7 ms | 11 ms | 3 ms | 21 ms |
| coloring of a random graph, 400 nodes, 880 edges | 11 ms | 3 ms | 109 ms | 122 ms |
| roster, 40 people, 28 days | 18 ms | 43 ms | 299 ms | 361 ms |
| hamilton k=16 | 5 ms | 7 ms | 238 ms | 250 ms |

Easy searches spend two thirds or more of their time before the search, and the translation costs about as
much as grounding. Parsing is 0.1 to 1 ms, or 6 ms for 10,000 facts given as text. Mapping is cheap too: a
module with 20,000 arcs and 10,000 nodes as objects solves in 250 ms, of which 8 ms is mapping.

## Semantics

**The rule.** Let P be all the text and facts of the session so far. `solve(A)` gives the answer sets of P
that satisfy A. There is no notion of a step in the semantics.

This differs from clingo on purpose. clingo's program parts are modules in the sense of Oikarinen and
Janhunen: each part is instantiated once against the atoms known by then, and the composition is only
meaningful if the parts define different atoms and form no positive loop between them. What clingo 5.8.3
does with these examples (each part grounded and solved in turn):

| first part | second part | clingo after both | from scratch, and a kasp session |
|---|---|---|---|
| `p(X) :- q(X). q(1).` | `q(2).` | `p(1)`: the old rule is not instantiated again | `p(1) p(2)` |
| `{a}. b :- a.` | `{c}. b :- c.` | error: `redefinition of atom` | 4 answer sets |
| `a :- not b.` | `b.` | `a b` | `b` |
| `{q(1)}. ok :- #count{X : q(X)} <= 1.` | `{q(2)}.` | `ok q(1) q(2)` is an answer set | it is not |
| `#external b. a :- b. a :- c. {c}.` | `b :- a.` | `a b` is an answer set, although nothing supports it | it is not |

clingo users write their parts so that this does not happen. A library that adds facts from a running
program cannot expect that. clingo gives an error for the second example only; for the third it notes that
`b` occurs in no rule head, and for the others it says nothing.

clingo's *externals* are the way to change something between calls: an atom declared `#external` is false,
true or free as assigned, until a later part defines it or it is released. In a session an assumption on a
choice atom does the same, and `assign` gives an external atom a value (stage 4). Declaring an atom external so
that a later part may define it is not needed: any atom may be defined later.

**A restriction is not needed.** One could ask for a declaration of what may grow (a module property such as
`open("edge/2")`), or reject additions that are not modular. Both make users prove something that kasp can
check on the ground program in a few milliseconds. When the check fails, the session starts over, and the
answer is still right.

How each construct behaves. The ground program is always that of P. "Kept" means that the engine survives,
with everything it has learnt, by the check of the next section (each row was tried in the prototype, except
those for weak constraints):

| addition | what is not monotone about it | what the session does |
|---|---|---|
| constraint | nothing | kept |
| rule or fact for new atoms only | nothing | kept |
| rule for an atom that already occurs in a rule | the atom gets another support, its completion clause is wrong | new engine |
| fact for such an atom | its rules disappear, and the atom from other bodies | new engine |
| atom that was underivable becomes derivable | the grounder had dropped `not b` from bodies, and perhaps made their heads facts; those rules now read differently | new engine; kept if only positive bodies mention it, since those rules had no instance |
| new atom for a choice element (`{ q(R,C) : row(C) } = 1 :- row(R).`, new column) | the constraint for the bounds has a longer `#count` | new engine |
| the same with elements of their own per step (`{ move(B,T) : block(B) } 1 :- time(T).`) | nothing: old instances keep their elements | kept |
| new element of an aggregate, also `X = #count{...}` | the old ground rule changes or disappears | new engine; kept if no old instance has the element |
| weak constraint, `#minimize` | the optimum | new engine, as always with weak constraints |
| `#show` | none for the search: which atoms are reported | kept |
| `#const` | may change any old rule | kept if the old rules are the same, otherwise new engine |
| `#external p : b. [v]` | an atom is external only while no rule defines it. A later rule makes its value void | new engine if the old program has the atom |
| rule that closes a positive loop with old rules | the loop needs a loop nogood | new engine: the rule has an old atom in its head |
| disjunction of an old and a new atom | the old atom gets another support | new engine |
| `-p` for an old `p` | a constraint `:- p(X), -p(X).` | kept |

An increment that is unsafe, or gives a predicate of a mapped class another arity, is an error, as from
scratch. So is half a statement, although a module accepts a statement split over two calls of `rules`.

## What stays valid, and why

Write G0 for the last ground program and G1 for the new one. Atoms are compared as atoms, not by number.
**G0 is a bottom of G1** if

1. every atom of G0 is in G1, and is a fact in both or in neither;
2. every rule of G0 is in G1, unchanged;
3. no other rule of G1 has an atom of G0 in its head;
4. G1 is marked inconsistent if G0 is.

Then the atoms of G0 split G1 in the sense of Lifschitz and Turner (*Splitting a logic program*, ICLP 1994).
Every answer set of G1, restricted to the atoms of G0, is an answer set of G0. For the engine it follows that

- *rule clauses, bodies, aggregates and weight constraints* of G0 are part of the translation of G1;
- *completion clauses* `¬a ∨ supports of a` stay, because by (3) no atom of G0 gets a new support;
- *loop nogoods* stay. A new positive dependency starts at a new atom, and old atoms depend on old atoms
  only, so no loop goes through both. The sets that can be unfounded among the old atoms are the same, with
  the same external supports. The same holds for the nogoods of the minimality check;
- *learnt clauses* and *values at decision level 0* follow from the clauses above, so they hold as well;
- *unsatisfiability* stays: without an answer set of G0 there is none of G1.

The new translation is the old one plus clauses for the new rules, and the engine appends them.

By kind of change:

| change | original clauses | learnt clauses, loop nogoods, level-0 values | activities, phases |
|---|---|---|---|
| other assumptions | valid | valid: assumptions are decisions, never clauses, so a learnt clause that needs one contains its negation | useful |
| G0 is a bottom of G1 | valid | valid, as above | useful |
| a new rule for an old atom `a` | the completion clause of `a` is too strong | any of them may have been derived from it, and nothing records which | sound |
| an old rule changed or gone | its clauses are wrong | as above | sound |
| further answer sets were enumerated | the blocking clauses exclude answer sets | those derived from blocking clauses are wrong | sound |
| a bound on the cost was used | valid | those derived from the bound, and the units that fix an optimum, are wrong | sound |
| a rule is removed (not offered) | wrong | wrong, except those derived without the rule | sound |

Activities and phases only order the decisions, so they are sound after any change, and could be copied to a
new engine. The prototype tried that for the atoms. The phases alone made the roster 4 times faster, but
changed nothing on graph coloring, the blocks world and hanoi (not a single conflict differs), probably
because a new engine first decides the variables of bodies. With the activities as well it was 1.3 to 3.8
times faster than a new engine without them, and a kept engine another 2 to 6 times, except on the blocks
world, where that run was slower. It is left out, but would be a small addition for the cases that need a new
engine.

**Enumeration.** The clauses that block answer sets could contain a *guard*, a fresh variable that is assumed
for one call. The prototype measured this: each further answer set then starts from decision level 0, which
takes 1.2 to 2 times as long on queens and hamilton and 20 times as long for 500 answer sets of coloring
n=1000 (283 ms instead of 14 ms). Instead, an iteration uses the session's engine for its *first* answer
set only. When it is asked for a second one, it takes the engine over: the assumptions become clauses, the
blocking clauses are added, and the session makes a new engine when it next needs one. If the session has
used its engine meanwhile, the iteration makes one of its own and blocks the answer set it has already
delivered. So an old sequence stays valid, an enumeration is as fast as today (22 ms for 500 answer sets of
the same coloring under an assumption), and blocking clauses never pile up in a session.

### Optimization

New weak constraints add only definitions to the SAT problem, so the clauses of the program would survive.
What an optimization leaves behind would not: the clauses learnt from a cost bound, the units that fix the
optimum of a level, and those for cost literals above the gap. They would need guards. A session therefore
solves a program with weak constraints with a new engine on the kept ground program. That can change later
without an effect on the API.

## State kept and changes needed

| state | kept in | memory: coloring n=1000 / n=5000 / queens n=40 / roster 40 × 28 |
|---|---|---|
| text, facts, identity map | session | small |
| ground program | session (stage 1) | 2.0 / 10 / 16 / 6 MB |
| engine: clauses, learnt clauses, activities, source pointers | session (stage 1) | 4.7 / 24 / 42 / 4 MB, plus up to 3 MB of learnt clauses |
| grounder: atom table, relations with indexes, ground rules before simplification | session (stage 3) | 2.9 / 15 / 20 / 6 MB more |

A session holds about what a solve needs at its peak today, but for as long as it lives. A plain solve holds
none of it afterwards.

**Session** (stage 1). `add` parses the new text only, as a further source of the same program (as for several
files on the command line), and rewrites and grounds the whole program. The parser keeps the constants apart
from the statements, so a later `#const` applies to all of them.

**Engine.** For assumptions, `SatSolver.solve(assumptions)` exists and does what is needed. The counters
become replaceable, so that each call has its own. On paths with new engines (threads, weak constraints),
assumptions are added to the ground program as constraints, and no solver code changes.

**Engine extension** (stage 2). First the check above: renumber G1 so that the atoms and rules of G0 come
first, and compare. That is one pass over G1 with a hash lookup per atom and rule
(`GroundProgram.continuing`). Then `translateRules` and `buildComponents` start at the first new rule
instead of rule 0, and the arrays per atom and per rule grow (`Engine.extendTo`).

**Grounder extension** (stage 3). The new program, after `CoreRewriter`, is compared with the old one. If
all old statements are still there, and no new one defines a predicate that the old program mentions
anywhere (heads, bodies, aggregates, `#external`, facts), the kept grounder grounds the new statements
only. This is what grounding from scratch does as well when it takes the new components last, which the
dependency order allows, since nothing old depends on them. The old predicates are complete, so nothing
the grounder assumed about them (certain, underivable, elements of aggregates) can change. `finish`
builds the ground program from the grounder's tables without using them up. (In a plain solve, the values of
external atoms become part of them; a session keeps them [apart](#stage-4-as-implemented).) An error while
extending leaves the tables half changed, so the grounder is then dropped.

It covers constraints, queries (`q(X) :- ...`), weak constraints and new layers of rules. New facts for an
old predicate (`time(7).`, `edge(3,8).`) ground the program again, usually with the engine kept.

### Full incremental grounding

For new facts of old predicates, the grounder would instantiate the old rules for the new atoms only
(semi-naively, as within a component today). The hard part is everything it has simplified. For each of these
it would have to know what it assumed, and take it back:

- `not b` dropped because `b` was underivable, and heads that became facts through that, transitively;
- atoms left out of bodies, and rules dropped, because an atom was certain;
- aggregates decided or assigned from their elements, and those encoded for recursion, with their atoms;
- which atoms `#external` declarations select, which depends on the whole ground program;
- the numbering of auxiliary atoms and the split of components.

A stop-and-start-over rule for these cases needs the same bookkeeping, at least to notice them. I estimate 500
to 900 lines in the part of kasp where review has found the most defects (the pass for #29 failed three
reviews at 400 lines). What it could save is the grounding time of a session with stages 1 to 3, where facts
are added to old predicates:

| | session | of which grounding | at most |
|---|---:|---:|---:|
| blocks world, 10 blocks, 5 instances | 415 ms | 194 ms | 1.9 × |
| blocks world, 12 blocks, 5 instances | 4,447 ms | 464 ms | 1.1 × |
| towers of hanoi, 5 disks | 185 ms | 68 ms | 1.6 × |
| random graph 300/600, 20 new edges, 3 instances | 308 ms | 143 ms | 1.9 × |

It would pay off for programs with a large, dominant grounding that get facts for old predicates again and
again, such as coloring n=5000 (374 of 440 ms). None of the uses that led to this issue has that shape. For
such a program there is a way without it: ground once with candidates as choices, and select them by
assumptions. A cheaper middle way is also possible later: keep the predicates that do not depend on the
changed one, and ground the others again. It helps `edge` in a coloring, but not `time` in a planner.

## Measurements

Prototype against today's code, in one warm JVM (OpenJDK 25, `-Xmx1g`, `nice`, a desktop with other light
load), median of 3 rounds after one for warm-up (1 or 2 rounds for the two slowest rows, blocks world with 12
blocks and 5 disks). Each figure is a sum over 1 to 5 instances. In
brackets: the speed-up over solving from scratch, and the number of conflicts. All columns had to agree on
every answer (satisfiable or not).

Queries, "is there an answer set with this atom?", on one program:

| | from scratch | kept ground program | kept engine without learnt clauses | kept engine |
|---|---:|---:|---:|---:|
| coloring n=1000, 60 queries | 1,723 ms (297) | 572 ms (3.0 ×, 286) | 183 ms (9.4 ×, 56) | 123 ms (14.0 ×, 74) |
| random graph 300/675, 60 queries | 1,847 ms (46,232) | 1,628 ms (1.1 ×, 45,612) | 359 ms (5.2 ×, 10,798) | 288 ms (6.4 ×, 6,632) |
| roster 20 × 14, 60 queries | 947 ms (24,595) | 704 ms (1.3 ×, 24,595) | 103 ms (9.2 ×, 1,888) | 104 ms (9.1 ×, 2,084) |
| queens n=20, 60 queries | 1,273 ms (6,993) | 600 ms (2.1 ×, 6,993) | 131 ms (9.7 ×, 1,672) | 113 ms (11.3 ×, 2,261) |
| hamilton k=10, 45 queries | 712 ms (25,792) | 642 ms (1.1 ×, 25,792) | 458 ms (1.6 ×, 18,495) | 565 ms (1.3 ×, 17,377) |

One statement added, then a solve, and so on. The first grounding is in every column. "Stage 2" grounds from
scratch and keeps the engine; "stage 3" also keeps the grounder:

| | from scratch | stage 2 | stage 3 |
|---|---:|---:|---:|
| random graph 300/675, 60 constraints | 1,501 ms (35,898) | 381 ms (3.9 ×, 3,416) | 241 ms (6.2 ×) |
| roster 20 × 14, 60 constraints | 1,198 ms (35,021) | 419 ms (2.9 ×, 1,837) | 234 ms (5.1 ×) |
| coloring n=2000, 20 constraints | 2,359 ms (215) | 2,205 ms (1.1 ×, 21) | 475 ms (5.0 ×) |
| random graph 300/600, 60 new edges | 533 ms (4,895) | 281 ms (1.9 ×, 276) | same as stage 2 |
| blocks world, 10 blocks, step by step | 550 ms (2,040) | 426 ms (1.3 ×, 846) | same |
| blocks world, 12 blocks, step by step | 5,775 ms (34,092) | 4,518 ms (1.3 ×, 22,849) | same |
| towers of hanoi, 4 disks, 15 steps | 46 ms (665) | 31 ms (1.5 ×, 202) | same |
| towers of hanoi, 5 disks, 31 steps | 522 ms (16,714) | 188 ms (2.8 ×, 2,966) | same |

- In a separate run that counted new engines, every addition of these kinds kept the engine.
- Planning, the usual example for multi-shot solving, gains the least: most of its time is the search at the
  last steps, which the earlier steps help only a little.
- A kept engine that forgets its learnt clauses after each call (except binary ones and reasons) is between
  1.5 times slower and 1.2 times faster than one that keeps them, also for the additions (at most 1.1 times
  slower, but 1.5 times for 5 disks). Which clauses survive matters less than that the engine does.
- Assumptions are cheap: 9,000 of them (a choice atom per node and color, all assumed false) took 15 ms per
  solve, against 12 to 16 ms for the program without these atoms.
- The search is heavy-tailed. Differences below about 1.3 times mean little here.

## Stages

Each stage is complete in itself, and stages 2 to 4 do not change the results of stage 1. Lines are estimates
for main code with documentation, from the prototype; tests come on top.

| stage | what | gain | lines | tests |
|---|---|---|---:|---:|
| 1 | `AspSession` with `add`, assumptions and `solve`. The ground program is kept between calls, and the engine too, on one thread without weak constraints. `add` grounds everything again and starts a new engine. | 1.3 to 14 × for queries, none for additions | 250 | 250 |
| 2 | The engine survives an `add` if the old ground program is a bottom of the new one | 1.1 to 3.9 × for additions | 90 | 60 |
| 3 | The grounder survives an `add` that defines only new predicates | 5 to 6 × for added constraints | 60 | 60 |
| 4 | `session.assign("open(3)", true)` for `#external` atoms. In a session, an external atom that no rule defines becomes a choice, and its value an assumption, so it can change with each call | as for queries | 90 | 80 |

### Stage 1 as implemented

About 255 lines of main code with 150 of documentation, and 520 of tests. `AspSession` holds everything it
was given in one object that never changes, and `add` puts a new one in its place once the new program is
ground, so an error cannot leave anything behind. `KeptProgram` in `AspSolver.kt` has the ground program, the engine and
the rule for enumerations. The solver itself did not change, except that its counters can be replaced.

What differs from the first version of this design, and why:

- **`pushDown` has no effect in a session.** The plan was to read the sources again at each `add`. That is not
  enough: an assumption may name a row that no rule uses, which was then not read, so `solve("emp(7)")`
  would have no answer set although the table has the row (from scratch, the constraint `:- not emp(7).`
  makes the source read it). Reading again also contradicts the snapshot, because rows may have changed or
  disappeared since. A session on a table too large to read whole needs a query (`fromQuery`) that selects
  the rows.
- **No navigation in assumptions.** `[e.skills](1,java)` stands for an atom that a rule defines, and that rule
  is in the ground program only if the program navigates the same path. The error says to define an atom for
  it. Likewise, named notation needs all columns, as a missing one is a variable.
- **Text is parsed one `add` at a time**, not joined and parsed again. So a position in a parse error refers to the
  text of that `add`, and half a statement is an error without a check of its own.
- **`#include` stays an error**, as in `module.solve()`. The first version spoke of files read once per
  session, but neither a module nor `Kasp.solve(text)` reads files.
- An object that is given again is written again, as it is then. The facts of the first time stay.

Measured through the public API, as [below](#measurements) but with all queries on one instance, so one
grounding is shared by more of them (median of 3 rounds after one for warm-up; conflicts in brackets):

| | from scratch | session | |
|---|---:|---:|---:|
| coloring n=1000, 60 queries | 1,737 ms (278) | 72 ms (41) | 24 × |
| random graph 300/675 (seed 3), 60 queries | 1,486 ms (39,769) | 100 ms (2,157) | 15 × |
| random graph 300/675 (seed 5), 60 queries | 1,801 ms (39,404) | 380 ms (5,802) | 4.7 × |
| roster 20 × 14, 60 queries | 1,049 ms (30,879) | 73 ms (637) | 14 × |
| queens n=20, 60 queries | 1,286 ms (7,088) | 76 ms (1,993) | 17 × |
| hamilton k=10, 45 queries | 748 ms (25,995) | 619 ms (18,222) | 1.2 × |
| roster 12 × 7 with weak constraints, 20 queries | 1,523 ms (61,779) | 1,491 ms (61,779) | 1.0 × |

The last row is the case where only the ground program is kept: a program that is quick to ground and slow to
optimize gains nothing.

Stage 1 is sound almost by construction: the ground program is made as today, and assumptions are a tested
feature of the SAT solver (core-guided optimization and the parallel enumeration use them). The only new
argument is the one for enumeration. Stage 1 fixes the whole API and its semantics, and it already serves
interactive configuration ("which options are still open?"), where the gain is largest.

### Stages 2 and 3 as implemented

Stage 2 is about 100 lines of new main code without documentation, of which 40 replace old ones; stage 3
is about 60. Plain solves do not use any of it, and their ground programs and answer sets are the same,
in the same order.

- **The check** is `GroundProgram.continuing`: the four conditions, tried in one pass. All four hold up,
  and each is needed (see [Tests](#tests)). `KeptProgram.grownTo` hands the engine to the program that
  continues the old one. An answer-set sequence of the old program that is read on makes an engine of its
  own.
- **The engine is extended when it is next used**, not in `add`. Several additions without a solve in
  between cost one extension, its time counts as solving, like that of a new engine, and an engine that
  fails while it is extended or searches (out of memory, say) is not put back: the next solve makes a new
  one.
- **`KeptGrounder` compares each program with the last one it grounded**, and does not rely on the
  session to tell it what is new. So it does not matter if a program that was grounded never became the
  session's. It forgets its tables before it extends them and keeps them again when that has succeeded,
  so after an error the session is unchanged, and the next `add` grounds everything.

What the first version of this design did not see:

- **The facts for external atoms have to be taken back.** `finish` makes `#external b. [true]` a fact,
  but the rules are grounded as if the value were not known. A kept grounder that saw `b` as a fact gave
  `#external b. [true]` followed by `#external z. [true] { z } :- not b.` the answer set `b z`: it
  dropped the rule for `z`, so that `z` was external. From scratch the rule defines `z`, and the answer
  set is `b`. Stage 2 undid these facts before the grounder went on. Since stage 4, a session's ground
  program has no such facts.
- **Statements are compared as a list, not as a set.** `{ z } :- z.` and later `1 { z } :- z.` are
  rewritten to the same choice, but only the one with a bound counts as a definition of an external `z`
  (issue #34), so the second must be seen as new, which makes the session ground everything again.
- **Predicates of facts count as mentioned**, also if no rule has them. That is stricter than needed.
- **A fact or rule that is given again** is new, and defines an old predicate: the program is ground
  again. The engine survives, because the ground program is the same.

Measured through the public API with programs written for the purpose, as those of the prototype are not
in the repository. One statement was added, then the first answer set searched for, and so on; the first
grounding is included. The added constraints and edges hold in some answer set found before, so that the
programs stay satisfiable. The planners have the goal at the last step as an assumption (from scratch: as
a constraint). Median of 3 rounds after 2 for warm-up in one JVM (OpenJDK 25, `-Xmx1g`, `nice`, a desktop
with other work, load average 6 to 9), sums over 1 to 3 instances, conflicts in brackets. All columns
agree on which calls have an answer set:

| | from scratch | stage 1 | stage 2 | stages 2 and 3 |
|---|---:|---:|---:|---:|
| random graph 300/675, 3 × 60 constraints | 3,777 ms (55,009) | 3,512 ms (55,009) | 1,536 ms (2.5 ×, 8,863) | 782 ms (4.8 ×) |
| roster 20 × 14, 2 × 60 constraints | 1,525 ms (25,384) | 1,369 ms (25,384) | 614 ms (2.5 ×, 436) | 270 ms (5.6 ×) |
| coloring n=2000 (4 colors), 20 constraints | 3,169 ms (0) | 2,888 ms (0) | 1,009 ms (3.1 ×, 0) | 510 ms (6.2 ×) |
| random graph 300/600, 3 × 60 new edges | 1,547 ms (3,176) | 1,469 ms (3,176) | 860 ms (1.8 ×, 99) | 929 ms (same) |
| blocks world, 10 blocks, 3 instances step by step | 458 ms (1,235) | 429 ms (1,047) | 355 ms (1.3 ×, 301) | 312 ms (same) |
| blocks world, 12 blocks, 2 instances step by step | 1,878 ms (4,632) | 2,086 ms (3,987) | 1,168 ms (1.6 ×, 2,314) | 1,591 ms (same) |
| towers of hanoi, 4 disks, 15 steps | 68 ms (1,836) | 73 ms (2,377) | 49 ms (1.4 ×, 1,124) | 49 ms (same) |
| towers of hanoi, 5 disks, 31 steps | 2,554 ms (79,661) | 2,177 ms (72,501) | 948 ms (2.7 ×, 28,720) | 1,068 ms (same) |

- "Same" means the same path: the last four rows add facts for an old predicate, so stage 3 does nothing
  for them. The differences there, up to 1.4 times, are the noise of the machine.
- The check is not free: with new facts, `add` takes about twice as long as grounding alone in the blocks
  world (211 to 240 ms instead of 124 ms in total). It pays off as long as the engine is kept, and is
  skipped if there is no engine to keep.
- In stage 3, a constraint added to the coloring still takes about 15 ms: the ground program is built
  again from the tables, and compared. Reusing its unchanged part would save most of that, if someone
  needs it.
- After a fact is added for an old predicate, the kept grounder and the engine number the atoms
  differently, so each later extension renumbers and hashes every rule. On a 4-coloring with 2,000 nodes,
  `add` of a constraint then takes 20 to 27 ms instead of 14 ms (found in review; from scratch it is 45 to
  50 ms).
- An addition that changes what the solver has gains nothing, and neither do weak constraints or several
  threads, beyond stage 3 if it applies.

### Stage 4 as implemented

About 50 lines of main code without documentation, of which 30 replace old ones, and 245 of tests. In a
session every external atom is a choice in the ground program, whatever its declaration says, and its value is
an assumption that `solve` adds to those of the call. So an assignment changes neither the ground program nor
the clauses, and the solver goes on. Whether an atom is external is decided where it always was, at the end of
grounding (`externalValues`), which for a session returns the atoms and their declared values with the ground
program (`GroundProgram.externals`) instead of building the values in. `{a}. :- not a.` has the answer sets of
`a.`, and `{a}. :- a.` those without the choice if no rule derives `a`, which holds for an external atom.

**The rule.** The session has the text so far, P, and the last value assigned to each atom. `solve` gives the
answer sets of P in which the declarations of each such atom have its value. What follows:

| case | in a session | clingo 5.6.2, `assign_external` |
|---|---|---|
| never assigned | the value of the first declaration, `false` if it gives none | same |
| `true`, `false`, free | as with `[true]`, `[false]`, `[free]`, until assigned again | same |
| not declared, unknown, or its condition is false | an error | no effect |
| defined by a rule or a fact | an error | no effect |
| `[release]` in any declaration | an error; the atom is false | no effect |
| defined by a later `add` | the rule decides, the value is void; it holds again if the rule is dropped because a later fact makes its body false | the rule decides; the atom does not become external again |
| another declaration added after the assignment | the assigned value stays | the new declaration's value replaces it |
| the condition becomes false later | no longer external, so false | stays external: a part is not ground again |
| `-a` | an atom of its own: with `a` and `-a` true there is no answer set | same |
| with assumptions | both must hold: `a` assigned false and assumed true gives no answer set | same |
| optimization, several threads | the values become constraints in the ground program for that call, like assumptions | |
| answer sets of an earlier call | stay valid: they have the values at the time of the call | |
| `add` or `assign` fails | values and program stay as they were | |

- **Which atoms are external does not depend on the values**, and is decided as for `[true]` and `[free]` in a
  plain solve, with the known differences to clingo (README, issues #29 and #34). One matters more now: `1 {a}
  :- a.` defines `a`, and `{a} :- a.` does not. The grounder tracked this only for declarations with `[true]`
  or `[free]`, as a false atom is false either way. For a session it does so for `[false]` too.
- **An error instead of no effect**, because a misspelt atom would otherwise go unnoticed. It can be relaxed later
  without breaking a caller; the other way round it could not.
- **A session's ground program is larger with externals.** A fact from `[true]` is no longer simplified away, and
  each external atom is one more rule and one more assumption per call, whether it is ever assigned or not. The
  kept engine places all assumptions before it checks for unfounded sets; checking after each of them made a call
  quadratic in programs with many externals and many loops (found in review). See the
  last two rows below: about 1 ms more per call for 280 such atoms, and up to 9 ms for 6,000 (that row varied by
  almost a factor of two between rounds).
- `{q} 1. #external q. [true] :- q.` has one answer set in kasp and none in clingo. It is the same in a session,
  where `q` cannot be assigned: a rule defines it for kasp.

Measured through the public API: 40 times, one atom is switched on or off, and one answer set asked for; the
first grounding is included. The program is satisfiable each time. Median of 3 rounds after 2 for warm-up, in one
JVM (OpenJDK 25, `-Xmx1g`, `nice`, load average 10):

| | roster 20 × 14, `off(P,D)` | 3-coloring of a random graph 3000/6000, `off(X,Y)` for each edge |
|---|---:|---:|
| from scratch, the atoms that are on as facts | 509 ms | 8,188 ms |
| `assign` | 45 ms (11 ×) | 409 ms (20 ×) |
| a choice, and all atoms assumed in each call | 57 ms (9 ×) | 1,067 ms (8 ×) |
| 40 calls without the external atoms | 13 ms | 291 ms |
| 40 calls with them, never assigned | 50 ms | 633 ms |

The API follows `solve(assuming = ...)`: one method for text, with constants and named notation, and one for an
`Atom`. `null` for free is what clingo's Python API has (`None`). Alternatives: an enum with the three values, or
`assign(atom, Boolean)` and `free(atom)`, which say more at the call but are more API; and literals as in an
assumption, `assign("open(3), not open(4)")`, which has no place for free.

Not planned: full incremental grounding, removing rules, keeping the engine across optimizations, and keeping
the engines of a parallel run.

## Tests

**Differential, from scratch as the oracle.** Solving from scratch is itself checked against brute force
(`OracleSpec`). For a random program (the generator of `ParallelGroundingSpec`: recursion, negation,
disjunctions, choices with bounds, aggregates, `#external`, pools, intervals), extended with rules for new
predicates, constraints and facts:

1. cut the shuffled statements into random increments;
2. after each `add`, compare all answer sets with those of `Kasp.solve` on the joined text, without
   assumptions and with random ones (from scratch: as constraints);
3. half of the runs use the test settings that restart and delete learnt clauses at every opportunity
   (`NO_GLUE`), so that a clause that should not have survived has an effect early;
4. an error must occur in both or in neither, and leave the session as it was.

The prototype passed this for stages 1 to 3, except that it does not recover after an error and was not
tested with weak constraints: 136,309 comparisons with 812,584 answer sets on 6,598 programs, without a
difference (75 seconds). Of 71,306 groundings 25,806 extended a kept grounder, and 61,156 of 70,329 updates
kept the engine, so the checks do not just fall back. Another 33,008 comparisons covered enumerations that
take the engine over, and those that find that the session has moved on.

**The test must be able to fail.** Taking out one condition at a time (old atoms in new heads, the
restriction to new predicates, blocking clauses that outlive a call) was found within the first 8 programs in
each case. The spec should have these as deliberately broken variants, and assert how often each path was
taken.

**Others:** the rows of the table under [Semantics](#semantics); weak constraints and optima after each `add`;
`threads = 2`; sequences read in turns with `add` and `solve`; a table of the clingo examples above; objects
from several increments; statistics per call; the ground program and the order of answer sets of plain solves
(the golden tests); a session with 1,000 additions in a JVM with 64 MB of heap.

**Stages 2 and 3** added layers to the programs of `SessionDifferentialSpec`, whose rules mostly define
predicates of their own, and constraints that a later definition changes. Of about 2,900 additions that
found a kept engine 2,660 kept it, and of 4,480 groundings 1,370 extended the grounder; the spec asserts
that each path is taken often. `SessionReuseSpec` has the rows of the table under [Semantics](#semantics)
with what each keeps, failures in the middle of an extension (an error, no stack, no memory), and a
comparison of extended ground programs with those from scratch, rule by rule: sharper than answer sets,
and faster.

Each condition was then taken out by hand, one at a time, in a copy: the four of the check, new
predicates only (also without the predicates of facts, and without those that only bodies mention), old
statements and facts still there, statements as a set, the values of external atoms, the raise scope of
the call, the engine or grounder dropped before it is extended, the loops of the new rules, blocking
clauses that outlive a call, and a sequence that takes over an engine that has moved on. All 18 variants
fail the tests, most of them in the table of `SessionReuseSpec`. The table matters: an earlier version of
the random spec alone missed 6 of the 11 variants it was tried with, because the programs that tell them
apart are rare.

1,000 additions with a query after each still run in a heap of 64 MB, both when each of them extends the
grounder and the engine and when each starts over. The from-scratch column above is the same before and after
stages 2 and 3, with the same conflicts; for 5 disks, the longest search, the medians of 12 runs in turns
were 2,226 and 2,237 ms.

**Stage 4.** `SessionDifferentialSpec` also runs its programs with external atoms that rules may define, and
assigns values between additions and calls. From scratch, each declaration `#external p(X) : c.` is preceded by
one for the assigned atom only, `#external p(X) : c, X = 3. [true]`. An assignment must be refused exactly if the
atom is not a fact with the value true and none with false, and must leave the solver as it is.
`SessionAssignSpec` has the rows of the table above. 14 broken variants were tried by hand, among them: values as facts or
as rules of the grounder, a value forgotten at an `add` or kept as an assumption when it is void, no check that
the atom is external, own bodies not tracked for `[false]`, values left out on several threads. The table finds
each of them, and the random programs all but one (a void value that is forgotten).

**Stage 1** has the tests for its paths: `SessionDifferentialSpec` (random pieces, assumptions, both
optimization strategies, threads, sequences read in turns, in part or not at all, errors) and
`SessionSpec`. The broken variants were tried by hand, not kept in the spec: engines whose blocking clauses
outlive a call, assumptions added as clauses, an engine shared with weak constraints, and five others were
each found within the first 8 programs. 1,000 additions with a query after each ran in a heap of 64 MB.

## Open decisions

The recommendations below were followed.

1. **How far to go.** *Recommendation: stage 1 now, stages 2 and 3 as separate changes after it, then stop.*
   Stage 1 can also stand alone, if queries are the main use. Full incremental grounding only with a real
   program whose sessions spend most of their time grounding.
2. **When `add` takes effect.** At once, with errors raised there and the session unchanged; or at the next
   `solve`, as `AspModule` does. *Recommendation: at once.* A session cannot remove a faulty rule later, so it
   must not accept one. The price is a grounding per `add`; a loop should be one `add { ... }`.
3. **Live inputs or a snapshot.** `AspModule.solve` maps the current contents of its inputs every time.
   *Recommendation: a snapshot, read once.* Otherwise each query pays for reading the inputs, and elements
   could disappear, which `add` rules out.
4. **Old sequences.** After another `add` or `solve`, an `AnswerSets` that is not read to its end either stays
   valid (at the price of a new engine if it is read on) or throws. *Recommendation: it stays valid*, since
   Kotlin sequences are easy to keep by accident; about 10 lines.
5. **Order of answer sets.** A kept engine finds a different first answer set than a fresh one.
   *Recommendation: accept and document it.* `module.solve()` stays reproducible.
6. **Switching things off.** A documented pattern (a choice atom with an assumption), or `assign` for
   `#external` (stage 4), which also has a default value. *Recommendation: the pattern first*, stage 4 when
   someone needs it or ports a clingo program. Both are there now.
7. **Why there is no answer set.** The solver already knows a subset of the assumptions that cannot hold
   together. `session.conflict(assuming)` could return it (about 20 lines; the subset is not minimal).
   *Recommendation: after stage 1*, as it does not affect the rest of the API.
8. **Names.** `AspSession`, `module.session()`, `solve(assuming = ...)`; the alternatives are `AspSolver` and
   `assume(...)` as a call that lasts until the next `solve`, as in the issue. *Recommendation: `AspSession`,
   with the assumptions as an argument*, since a separate `assume` leaves open how long it holds.
