# Parallel grounding

Design and measurements for issue #14: ground a program on several threads so that the ground
program stays *byte for byte* the same as with one thread.

In short: other threads run parts of a large join, and the calling thread turns the results into ground
rules in the order of the sequential grounder. That pays off where the join dominates (coloring with 20,000 nodes: 7.2 s on one thread, 1.4 s on eight).
Where it does not, it gains nothing (transitive closure, where 2 to 3% of the time is join), and a rule
whose join yields an instance for nearly every candidate it visits is not split at all: the calling
thread finds out on a first part, which it grounds itself, or backs off when the threads do less of the
work than it does. It is tied to the existing thread option (`SolveOptions.threads`, `-t N`), and one
thread runs the sequential code.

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
of its candidates (a part has about 8), and the calling thread grounds the other candidates of the
part itself, as on one thread, so that it raises the error where one thread would. That holds for a
stack overflow as well: the other threads have the default stack size, which can be smaller than the
caller's, and a part that overflows it is grounded again on the calling thread.

Threads read shared tables without locks. This is safe because what they read does not change during
a pass: relations other than the head's, and their indexes, which are looked up before the parts
start. The split match may read the head's own relation while it grows, so it uses the arrays as they
were at the start; growth replaces the arrays and writes only beyond the old end. Each thread has its
own copy of the compiled plan, whose steps contain buffers.

**Scheduling** (`OrderedTasks`). With `-t N`, N threads compute parts, at most 4 per thread ahead
of the one that is due. When the part that is due is not started, the calling thread computes it;
when another thread is busy with it, the calling thread waits. (Computing a later part meanwhile,
as a first version did, delays the due one by as long as that later part takes.)

**Memory.** A part holds at most 2^16 words: a reference or number per variable and matched atom
of each instance, about 48 per ground rule (parts of constraints keep their rules in a set, without
duplicates). A part that would hold more ends after its last complete chunk, and the calling thread
grounds its other candidates itself. With the parts ahead, results in transit take some megabytes
per thread (2 MB for the words, plus terms that instances compute, such as `X+Y`), whatever the
rule. The ground program itself is the same as on one thread.

**Ending.** The parts of a split look at a shared flag every 4,096 candidates of a match. Once the
calling thread no longer wants their results (an error, or the split ends early, see below), it sets
the flag, and returns only when none of them runs any more. When grounding ends, normally or with an
error, its threads have ended too.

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
- after 2N parts, it compares the time the parts took with the time it took to take their results,
  and stops splitting when the parts took less;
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
average of 5 to 12 from other work). "Before" is commit `b5fa83b`; the column for 1 thread shows the
sequential improvements described under [Alternatives](#alternatives). The last column is the first
version of this work (`17589a2`), before the changes for memory, errors and dense joins. `dense` is
`n(1..n). bad(X) :- n(X), n(Y), n(Z), X+Y > Z.`

| ms | before | 1 thread | 2 threads | 4 threads | 8 threads | 1 → 8 threads | first version, 8 threads |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure n=300 | 117 | 66 | 80 | 71 | 55 | noise | 83 |
| closure n=1000 | 1,497 | 953 | 902 | 899 | 954 | 1.0 | 1,071 |
| closure n=2000 | 7,320 | 4,626 | 5,831 | 4,584 | 4,468 | 1.0 | 4,756 |
| coloring n=5000 | 564 | 526 | 326 | 202 | 143 | 3.7 | 149 |
| coloring n=20000 | 7,656 | 7,170 | 3,962 | 2,275 | 1,415 | 5.1 | 1,472 |
| queens n=40 | 239 | 223 | 161 | 129 | 91 | 2.5 | 94 |
| queens n=80 | 2,990 | 2,305 | 1,463 | 1,131 | 1,025 | 2.2 | 935 |
| hamilton k=20 | 26 | 19 | 17 | 17 | 18 | noise | 21 |
| dense n=300 | 2,951 | 2,137 | 2,187 | 2,153 | 2,176 | 1.0 | 3,674 |

The speed-up for coloring is close to the bound up to 4 threads; with 8, the slower cores take part.
Queens with 80 rows is about 10% slower on 8 threads than with the first version. A likely cause
(not verified): the parts of its column constraint, `:- q(R1,C), q(R2,C), R1 < R2.`, hold some
25,000 ground rules each, more than a part may hold; they are followed by smaller parts, and the
parts computed ahead are discarded. The dense join is grounded on one thread after a first part
(the first version took 3.7 s on 8 threads here, and ran out of memory with a heap of 256 MB for
n=600); on one thread it got faster with the last change under [Alternatives](#alternatives).
Single runs of the closure vary by up to 30% on this machine, which explains its column for 2 threads.
In a fresh JVM the gain is smaller for short runs: with the first version, `kasp --ground` on
coloring took 10.4 s before, 9.5 s on one thread and 3.0 s on eight for n=20000, but for n=5000 and
queens n=40 the differences were within the noise.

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
  `-t 8`, where the split is given up after a first part, it did not, and grounding took 21 s
  instead of 13.5 s on one thread (now both 14.5 s).

## Tests

`ParallelGroundingSpec` splits every match that can be split, into parts of one candidate, and compares
the text of the ground program (or the error) with that of one thread, for 2, 3 and 8 threads: all
golden cases, all examples, and 1,500 random programs with recursion, negation, disjunctions,
choices, pools, intervals, `#external`, weak constraints and (recursive) aggregates. With 2 threads
every split goes on to the end; with 3, parts hold at most 24 words, so that most end early and the
calling thread grounds the rest; with 8, the split backs off as by default. Larger benchmark
programs run with the default thresholds, and `--ground -t N` on a program with `#include`.

Regression tests for the problems of a first version: a dense join (`bad(X) :- n(X), n(Y), n(Z),
X+Y > Z.` with n = 300) grounded with `-t 8` and `-t 3` in a JVM with 64 MB of heap (one thread
needs less than that; the first version ran out of memory); an error in the first instance of a weak
constraint whose other parts have millions of instances, which must come within 5 s, the same as on
one thread, with no grounding thread left when `solve` has raised it; and terms nested 5,000 deep,
which overflow the stack of the other threads (given 200 KB for the test) but not that of the
calling thread.
