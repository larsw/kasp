# Parallel grounding

Design and measurements for issue #14: ground a program on several threads so that the ground
program stays *byte for byte* the same as with one thread.

In short: other threads run parts of a large join, and the calling thread turns the results into ground
rules in the order of the sequential grounder. That pays off where the join dominates (coloring with 20,000 nodes: 7.2 s on one thread, 1.4 s on eight).
Where it does not, it gains nothing (transitive closure, where 2 to 3% of the time is join). A rule
whose join yields an instance for nearly every candidate it visits gains nothing either: the calling
thread grounds a first part itself and does not split the rule if that part shows it, and otherwise
backs off after a few parts per thread, once these show it (the first part may come from a sparse
region of the join) or the threads do less of the work than it does. By default grounding uses as many threads as the solver
(`SolveOptions.threads`, `-t N`); `SolveOptions.groundingThreads` (`--ground-threads N`) sets the
grounding threads separately. One grounding thread runs the sequential code.

## Settings

The two thread counts combine as follows:

| `SolveOptions` | command line | grounding | solving | answer sets |
|---|---|---|---|---|
| default | | 1 thread | 1 thread | same order on every run |
| `threads = N` | `-t N` | N threads | portfolio or parallel enumeration | same set (same optimum), order and first answer set can differ |
| `groundingThreads = N` | `--ground-threads N` | N threads | 1 thread | same as the default, in the same order |
| `threads = M, groundingThreads = N` | `-t M --ground-threads N` | N threads | M threads | as with `-t M` |

`groundingThreads = 0` (the default) means as many as `threads`. The ground program, and with it
`kasp --ground`, does not depend on the grounding threads. The solver on one thread is
deterministic, so the third row gives the answer sets of a sequential run, in the same order. Only
the time it takes shows that the grounder ran in parallel. `Kasp.ground` always grounds on one thread.

## Where the time goes

CPU samples (JFR, warm JVM) inside `Grounder.run`, before this work, on the programs of
`docs/whitepaper/bench`:

| | closure n=1000 | closure n=2000 | coloring n=5000 | coloring n=20000 | queens n=80 |
|---|---:|---:|---:|---:|---:|
| join (matching, comparisons) | 2% | 3% | 89% | 95% | 53% |
| numbering atoms, adding them to relations | 19% | 19% | 2% | 1% | <1% |
| body, head and rule of each instance | 10% | 8% | 5% | 3% | 27% |
| `#count` over all `path` atoms | 48% | 53% | – | – | – |
| final simplification and compaction | 21% | 17% | 3% | 2% | 19% |

The two instances named in the issue are opposites. **Coloring** tests n² pairs of nodes to find 2n
edges: almost all work is a join that yields little. **Closure** derives a new atom with nearly every
pair it visits: the time goes to hash tables that decide *whether an atom is new and what its number
is*, which is the sequential part by definition.

## What makes the order matter

While a rule is instantiated, each instance may

1. number atoms that occur for the first time (the numbers order the atoms in bodies and output);
2. make atoms possible, which later matches *of the same pass* already see
   (`t(X,Z) :- t(X,Y), t(Y,Z)`: the second match visits atoms added by earlier instances);
3. make atoms certain, which removes them from the bodies of later instances, and drops later rules.

Instances must therefore *take effect* in the sequential order. Finding them need not happen in
that order, as long as the search does not read what the instances change.

## Design

A pass over a rule is a plan: a list of matches, comparisons and assignments. The candidates of one
match (the first with enough of them) are divided into consecutive parts, and for each part a
thread runs the plan from that match on. The calling thread consumes the parts in order. What the
other threads may do depends on the rule:

- **Rules with a head.** Only the join is done in parallel, up to the *cut*: the first later match
  on a predicate of the rule's own head (point 2 above), or the first later aggregate (grounding its
  elements may number atoms). The result of a part is a list of bindings. For each one the calling
  thread continues the plan after the cut and emits the instance, exactly as if it had done the join.
  The split match itself may read the rule's own head predicate: its candidates are fixed when
  it starts, also in the sequential grounder.
- **Constraints and weak constraints.** They are grounded last, when all atoms are known, and derive
  none. The other threads do everything, aggregates included; a part is a list of finished ground
  rules, and the calling thread only adds them to the output set.
- **The final simplification** maps every rule independently (facts are known by then): also done
  in parts, with the duplicates removed in order.

The output is the same by construction, not by repair: every shared table is changed by one
thread, in the sequential order. Errors too: an error ends its part after the last complete chunk
of its candidates (a part has about 8). The calling thread stops the other parts, waits until they
have ended, and grounds the other candidates of the part itself, as on one thread, so that it raises
the error where one thread would. That holds for a stack overflow as well, also one while a thread
compiles its copy of the plan (terms nested thousands deep): the other threads have the default stack
size, which can be smaller than the caller's, and a part that overflows it is grounded again on the
calling thread. So does running out of memory on another thread.

Threads read shared tables without locks, except for building an index. This is safe because what
they read does not change during a pass. The relations of the matches up to the cut, and their
indexes, are looked up by the calling thread before the parts start. The split match may read the
head's own relation while it grows, so it uses the arrays as they were at the start; growth replaces
the arrays and writes only beyond the old end. In constraints, the matches inside aggregates look up
their relations on the other threads, when all atoms are known; the first to need an index on a
relation builds it, under the relation's lock (`Relation.index`). Each thread has its own copy of the
compiled plan, whose steps contain buffers.

**Scheduling** (`OrderedTasks`). With `-t N`, N threads compute parts, at most 4 per thread ahead
of the one that is due. When the part that is due is not started, the calling thread computes it;
when another thread is busy with it, the calling thread waits. (Computing a later part meanwhile,
as a first version did, delays the due one by as long as that later part takes.)

**Memory.** A part holds at most 2^16 words (512 KB), and all parts of a split computed ahead at
most 2^21 words (16 MB) together, whatever the number of threads. A part is charged a word per
variable and matched atom of each instance of a rule with a head (for the room in its arrays,
before it is used), and for a ground rule what it takes: 32 words, 3 per atom, and for each element
of an aggregate 16 more, besides its atoms and terms. (Parts of constraints keep their rules in a
set, without duplicates; a constraint with a `#count` over thousands of atoms has rules of tens of
thousands of words, and the parts of each thread keep their own copies of the rules they find.) A
part that would go beyond either bound ends after its last complete chunk; the calling thread stops
the other parts and grounds the rest of that part itself, and the parts that follow are smaller. So
the results in transit take at most 16 MB, plus terms that instances compute (such as `X+Y`), plus,
on each thread, the rule it is grounding. The ground program itself is the same as on one thread.

**Ending.** The parts of a split look at a shared flag every 4,096 candidates of a match, and every
4,096 values of an interval or of an aggregate that assigns a variable. Once the calling thread no
longer wants their results (a part that ended early, an error, or the split ends, see below), it sets
the flag, and goes on only when none of them runs any more. When grounding ends, normally or with an
error, its threads have ended too, also if starting one of them failed: ending them allocates
nothing.

**When to split** (`GroundParallelism`). The candidates a pass visits are estimated from the sizes of
relations and indexes. Below 200,000 (about a millisecond) the pass stays on one thread; parts aim at
50,000. If one candidate of the match is more work than 4 parts, a later match is split instead
(for every candidate of this one). With one thread none of this runs.

A large join is not enough, though. For a rule with a head, the calling thread turns every instance
into a rule itself, and if the join yields an instance for nearly every candidate (as in
`bad(X) :- n(X), n(Y), n(Z), X+Y > Z.`), that is most of the work, and copying the instances between
threads makes it more. So the split *backs off*:

- the calling thread grounds the first part itself, counting the candidates it visits and the
  instances: with fewer than 4 candidates per instance, the rule is not split;
- after 2N parts, it stops splitting when the parts took less time than it took to take their
  results, or when the first part and the parts so far, together, found an instance for every 4
  candidates or fewer. The first part alone can mislead: in the dense join it covers the
  smallest values of `X` and `Y`, where only 1 candidate in 14 is an instance, while 5 in 6 are
  over the whole join. Counted over the parts, the split ends within the first value of `X`;
  the time alone did not end it, as copying the instances keeps the other threads about as busy as
  the calling thread, which made grounding 20% slower on 16 threads than on one in a fresh JVM;
- a part that failed ends the split, and so does a part of a single candidate that was too large to
  hold. Other parts that were too large to hold are followed by smaller ones, with half as many
  candidates as fitted: the constraints of n-queens yield many ground rules per candidate, but the
  other threads do most of the work for them.

Once a split has ended, the calling thread grounds the rest of the pass, and the rule is not split
again in that run. These decisions depend on timing, but the ground program does not depend on them.

### Coverage of recent language features

- *Recursive aggregates*: rules with them are passes like others. Encoding an aggregate, which adds
  auxiliary atoms and rules, happens when an instance is emitted, hence in order.
- *Pools* and `#include` are expanded by the parser; the grounder never sees them.
- `#external` declarations are rules with a head; their values are decided at the end, on one thread.
  If a rule with an aggregate may matter for that, the rules that the external atoms depend on are
  grounded for it beforehand, and their values are decided first. That is done on one thread: it has a
  limit on its work, which takes a second or two, and whether the limit is reached must not depend on
  the number of threads.

## What stays sequential

- Numbering atoms, filling relations and indexes, and removing duplicate rules: hash table insertions
  whose order is the result.
- Components and passes of a recursion: each needs the atoms of the one before.
- Elements of aggregates in rules with a head, conditions of choice heads.
- The join itself after the cut, for example the second match in `t(X,Z) :- t(X,Y), t(Y,Z)`.
- Rules whose join yields an instance for nearly every candidate, and splits that back off (see
  *When to split*).

## Expected speed-up

By Amdahl's law with parallel share p, the speed-up on N threads is 1 / (1 - p + p/N):

| | p | 2 threads | 4 threads | 8 threads | limit |
|---|---:|---:|---:|---:|---:|
| closure (join) | 0.03 | 1.02 | 1.02 | 1.03 | 1.03 |
| coloring n=5000 (join) | 0.89 | 1.8 | 3.0 | 4.5 | 9 |
| coloring n=20000 (join) | 0.95 | 1.9 | 3.5 | 5.9 | 20 |
| queens n=80 (join, bodies, about half of the simplification) | 0.70 | 1.5 | 2.1 | 2.6 | 3.3 |

These are upper bounds: collecting results costs something, the clock drops as cores are loaded, the
garbage collector already uses several threads, and cores of hybrid processors differ.

## Measurements

Grounding time (`--stats`) in a warm JVM: median of the runs in three rounds, in which the
configurations took turns; the first run of each JVM is left out. The machine is an Intel Core Ultra 7 165H
(a laptop: 6 fast cores with 2 threads each, 10 slower ones) with OpenJDK 25, and was not idle (a load
average of 4 to 19 from other work, highest in the first and last round). "Before" is commit
`b5fa83b`; the column for 1 thread shows the sequential improvements described under
[Alternatives](#alternatives). The last column is the previous version of this work (`ac11ebd`),
before the changes for the memory of large ground rules, the stack of the other threads while
compiling, stopping parts in long loops and backing off on dense joins. `dense` is
`n(1..n). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.`

| ms | before | 1 thread | 2 threads | 4 threads | 8 threads | 1 → 8 threads | previous version, 8 threads |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure n=300 | 117 | 69 | 67 | 74 | 52 | noise | 51 |
| closure n=1000 | 1,447 | 888 | 1,035 | 982 | 934 | 1.0 | 922 |
| closure n=2000 | 7,806 | 4,629 | 4,604 | 4,821 | 5,126 | 0.9 | 6,044 |
| coloring n=5000 | 546 | 536 | 314 | 229 | 189 | 2.8 | 172 |
| coloring n=20000 | 8,092 | 7,527 | 4,177 | 2,224 | 1,370 | 5.5 | 2,666 |
| queens n=40 | 300 | 212 | 182 | 121 | 112 | 1.9 | 110 |
| queens n=80 | 5,661 | 2,485 | 2,142 | 1,265 | 984 | 2.5 | 1,052 |
| hamilton k=20 | 26 | 18 | 18 | 25 | 17 | noise | 19 |
| dense n=300 | 3,058 | 2,135 | 2,187 | 2,156 | 2,142 | 1.0 | 2,120 |

The speed-up for coloring is close to the bound up to 4 threads; with 8, the slower cores take part.
The changes since the previous version cost nothing measurable on these programs: their parts hold
far less than the budgets, and their constraints have no aggregates. The differences in its column
(coloring n=20000, closure n=2000) are within the noise of this loaded machine, where single runs
of the closure vary by up to 30%; the closure gains nothing from threads, and 8 of them compete with
the other work for the cores. The dense join is grounded on one thread: for n=300 after the first
part, which this thread grounds itself.

For n=600 the first part covers a sparse region of the join, and in a fresh JVM (`kasp --ground`,
two runs each) the previous version went on splitting to the end: 14.7 s on one thread, 15.2 s on 8
and 17.9 s on 16. Counting instances over all parts, the split ends within the first value of `X`:
14.6 s, 15.0 s and 14.7 s. In a fresh JVM the gain is smaller for short runs: with the first version
(`17589a2`), `kasp --ground` on coloring took 10.4 s before, 9.5 s on one thread and 3.0 s on eight for n=20000, but
for n=5000 and queens n=40 the differences were within the noise.

### A second machine

The same programs on an Intel Core Ultra 7 265 (8 fast and 12 slower cores, no SMT) with OpenJDK 25,
after rebasing onto `081e863`. The grounder was called directly (no parsing or printing) in a warm
JVM, five rounds in which the thread counts took turns, the first round left out; "before" is
`081e863` itself, in a JVM of its own. Other jobs shared the machine (load average 8 to 28). The
single-thread time of one program varied by up to 55% between JVMs, in CPU time as well, depending
on the cores the thread ran on. The gap between "before" and "1 thread" for coloring n=20000 is
within that noise: in four alternating JVMs, its median on one thread was 3.9 to 5.7 s before and
3.6 to 5.6 s after.

| ms | before | 1 thread | 2 threads | 4 threads | 8 threads | 16 threads | 1 → 8 threads |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure n=1000 | 740 | 382 | 434 | 455 | 439 | 482 | 0.9 |
| closure n=2000 | 2,755 | 1,876 | 1,781 | 1,737 | 1,919 | 1,957 | 1.0 |
| coloring n=5000 | 341 | 369 | 234 | 158 | 118 | 101 | 3.1 |
| coloring n=20000 | 4,874 | 5,675 | 3,316 | 1,961 | 1,174 | 1,053 | 4.8 |
| queens n=40 | 106 | 137 | 90 | 79 | 65 | 82 | 2.1 |
| queens n=80 | 1,646 | 1,604 | 1,057 | 773 | 596 | 530 | 2.7 |
| dense n=300 | 2,663 | 1,855 | 1,668 | 1,574 | 1,640 | 1,546 | 1.1 |

The picture is the one above: coloring and queens gain, closure and the dense join do not, and
more than 8 threads adds little. The ground program had the same hash in every run, before and
after, on every number of threads. From the command line, in a fresh JVM (three runs each),
`kasp -n 3 --stats -c n=20000 coloring.lp` took 4.2 s (grounding 3.6 s) and with
`--ground-threads 8` 1.9 s (grounding 1.1 s), and printed the same three answer sets in the same
order.

## Alternatives

**Local tables, merged and renumbered** (the idea in the issue). Each thread grounds rules or strata
into its own atom table; a merge renumbers the atoms in a fixed order.

- For constraints, "local tables merged in order" *is* what is implemented, without renumbering: they
  add no atoms.
- For rules that derive atoms, renumbering is not enough. Whether an atom is certain changes which
  rules and which body literals exist (point 3), so the merge would have to redo the simplification.
- The merge has to look up every atom of every local table in the global one. In the closure program
  that lookup *is* the cost, so it would be done twice, not in parallel.

**Independent rules or strata in parallel.** The benchmark programs are chains
(`node → edge → col → constraint`), and one rule dominates each: at best a factor near 1 for coloring,
and 2 for queens, whose two diagonal constraints cost the same. Dividing one rule into parts does
not depend on the shape of the program.

**Concurrent hash tables with canonical numbering afterwards.** Let all threads insert atoms, then
sort by (rule, position of the instance) to restore the numbers. That parallelises the insertions,
but point 2 remains: which instances a pass finds depends on what it has added so far. It would need
passes that see only the atoms of earlier passes, which changes the order of today's output, and
would slow down one thread.

**A filter for duplicates on the other threads.** In a recursion over a dense graph most instances
derive an atom that is already certain, and emitting them does nothing. Other threads could recognise
those, if they and the calling thread took turns (the atom table must not change while it is read).
On a closure over a graph with 600 nodes and average degree 20, about 7 million instances derive
360,000 atoms, and grounding gains nothing from the present design. This is the most promising extension,
but no benchmark program has this shape, so it is left out.

**Making the sequential part cheaper.** For closure this beats any parallel scheme, and it raises the
limit for the others. Four changes, all without effect on the output, came with this work:

- the values of an aggregate with only certain elements no longer remove duplicate tuples a
  second and a third time (the elements are distinct already);
- the final compaction no longer looks up the number of every atom by its hash;
- ground rules compute their hash once, where they are made, and mix it well: the hash of a list of
  two small numbers takes few values, and hundreds of thousands of constraints with two literals
  collided;
- the literals of a ground body are sorted and freed of duplicates in place. Most bodies are empty
  or short, and `distinct().sorted()` allocated sets that the JIT compiler removed only when it
  inlined enough. On the dense join `bad(X) :- n(X), n(Y), n(Z), X+Y > Z.` with n = 600 and
  `-t 8`, where the split was given up after a first part, it did not, and grounding took 21 s
  instead of 13.5 s on one thread (now both 14.5 s).

## Tests

`ParallelGroundingSpec` splits every match that can be split, into parts of one candidate, and compares
the text of the ground program (or the error) with that of one thread, for 2, 3 and 8 threads: all
golden cases, all examples, and 1,500 random programs with recursion, negation, disjunctions,
choices, pools, intervals, `#external`, weak constraints and (recursive) aggregates. With 2 threads
every split goes on to the end; with 3, a part holds at most 96 words (two or three small ground
rules) and the parts ahead at most 160, so that most end early and the calling thread grounds the
rest; with 8, the split backs off as by default. Larger benchmark programs run with the default
thresholds, and `--ground -t N` on a program with `#include`.

The answer sets are compared too: for the examples and 400 random programs, solving on one thread
after grounding on one thread and on 2, 3 and 8 threads, split as described above, gives the same answer sets in the
same order, each with its atoms in the order of their numbers and the same cost. So does
`groundingThreads = 2` and `8` through `Kasp.solve` on a coloring instance large enough to be split
with the default thresholds. `BinaryCompatibilitySpec` checks that code compiled against the 0.3.0
constructor and `copy` of `SolveOptions` still links, and grounds on as many threads as it solves on.

Regression tests for the problems found in reviews, each of which fails with the version before
its fix:

- a dense join (`bad(X) :- n(X), n(Y), n(Z), X+Y > Z.` with n = 300) grounded with `-t 8` and `-t 3`
  in a JVM with 64 MB of heap (one thread needs less than that; the first version ran out of memory);
- a constraint with a `#count` over 3,000 atoms in each ground rule (`q(1..n). { p(1..k) }.
  :- q(Y), q(Z), Z <= Y \ 20, Z >= Y \ 20, #count{ X : p(X), X != Z } > 3.`, n = 2,000) grounded
  with `-t 8` in a JVM with 64 MB of heap: charged 48 words for each rule, the parts ahead held more
  than the heap. In the same JVM, parts whose rules exceed the budget of a part, or together that of
  the parts ahead, end early;
- an error in the first instance of a weak constraint whose other parts have millions of instances,
  which must come within 5 s, the same as on one thread, with no grounding thread left when `solve`
  has raised it; and the same where each other instance loops over 300,000 values of an interval
  (the parts looked at their flag only in matches, and took minutes to end);
- terms nested 5,000 deep, which overflow the stack of the other threads (given 200 KB for the test)
  but not that of the calling thread, while matching; and a rule nested 3,000 deep, which overflows
  it while a thread compiles its copy of the plan (that error was raised instead of the part being
  grounded again).

Apart from the tests, a run with injected faults (parts that end early, fail or overflow the stack at
random, also while compiling the plan; grounders that cannot be created; budgets of a few words;
random back-off decisions and part sizes; delays on the threads) compared the ground program with
that of one thread on the golden cases, the examples and 3,500 random programs, with two seeds:
46,680 runs, without a difference.
