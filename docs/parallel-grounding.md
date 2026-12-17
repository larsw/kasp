# Parallel grounding

Design and measurements for issue #14: ground a program on several threads so that the ground
program stays *byte for byte* the same as with one thread.

In short: other threads run parts of a large join, and the calling thread turns the results into ground
rules in the order of the sequential grounder. That pays off where the join dominates (coloring with 20,000 nodes: 7.0 s on one thread, 1.6 s on eight)
and does nothing where it does not (transitive closure, where 2 to 3% of the time is join).
It is tied to the existing thread option (`SolveOptions.threads`, `-t N`), and one thread runs the
sequential code.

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
thread, in the sequential order. Errors too: an error ends its part, and is thrown when the part is
due, after the instances before it.

Threads read shared tables without locks. This is safe because what they read does not change during
a pass: relations other than the head's, and their indexes, which are looked up before the parts
start. The split match may read the head's own relation while it grows, so it uses the arrays as they
were at the start; growth replaces the arrays and writes only beyond the old end. Each thread has its
own copy of the compiled plan, whose steps contain buffers.

**Scheduling** (`OrderedTasks`). At most 4 parts per thread are computed ahead, which bounds the
memory. When the part that is due is not started, the calling thread computes it; when another
thread is busy with it, the calling thread computes a later one.

**When to split** (`GroundParallelism`). The candidates a pass visits are estimated from the sizes of
relations and indexes. Below 200,000 (about a millisecond) the pass stays on one thread; parts aim at
50,000. With one thread none of this runs.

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
(a laptop: 6 fast cores with 2 threads each, 10 slower ones) with OpenJDK 25, and was not idle. "Before" is
commit `b5fa83b`; the column for 1 thread shows the sequential improvements described under
[Alternatives](#alternatives).

| ms | before | 1 thread | 2 threads | 4 threads | 8 threads | 1 → 8 threads |
|---|---:|---:|---:|---:|---:|---:|
| closure n=300 | 157 | 96 | 103 | 106 | 81 | noise |
| closure n=1000 | 1,544 | 1,136 | 1,150 | 1,192 | 1,166 | 1.0 |
| closure n=2000 | 8,000 | 5,308 | 5,149 | 4,962 | 5,017 | 1.1 |
| coloring n=5000 | 575 | 564 | 343 | 218 | 169 | 3.3 |
| coloring n=20000 | 7,873 | 7,039 | 4,018 | 2,145 | 1,557 | 4.5 |
| queens n=40 | 284 | 228 | 150 | 139 | 127 | 1.8 |
| queens n=80 | 3,277 | 2,640 | 1,497 | 1,075 | 919 | 2.9 |
| hamilton k=20 | 33 | 34 | 31 | 24 | 23 | noise |

The speed-up for coloring is close to the bound up to 4 threads; with 8, the slower cores take part.
Queens gains a little more than its bound, which was computed from the profile before the sequential
part got cheaper. In a fresh JVM the gain is smaller for short runs: `kasp --ground` on
coloring takes 10.4 s before, 9.5 s on one thread and 3.0 s on eight for n=20000, but for n=5000 and
queens n=40 the differences are within the noise.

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
limit for the others. Three changes, all without effect on the output, came with this work:

- the values of an aggregate with only certain elements no longer remove duplicate tuples a
  second and a third time (the elements are distinct already);
- the final compaction no longer looks up the number of every atom by its hash;
- ground rules compute their hash once, where they are made, and mix it well: the hash of a list of
  two small numbers takes few values, and hundreds of thousands of constraints with two literals
  collided.

## Tests

`ParallelGroundingSpec` splits every match that can be split, into parts of one candidate, and compares
the text of the ground program (or the error) with that of one thread, for 2, 3 and 8 threads: all
golden cases, all examples, and 1,500 random programs with recursion, negation, disjunctions,
choices, pools, intervals, `#external`, weak constraints and (recursive) aggregates. Larger benchmark
programs run with the default thresholds, and `--ground -t N` on a program with `#include`.
