# Handoff

State of the project when work stopped on 2026-12-21, and how to continue. Delete or rewrite this file when it is stale.

## Where things stand

- `main` has all the fixes below, pushed. POMs say `0.4.0-SNAPSHOT`. **0.4.0 is not tagged or released.** The whitepaper already calls it the fourth release.
- Merged and closed since 0.3.0: #10, #11, #12 (Hamiltonian search), #13 (native-image script), #14 (parallel grounding, `--ground-threads`), #16 (pools, `|X|`, `#include`, `#program`, `#external`, recursive convex aggregates), #19 and #22 (selection and join push-down, opt-in), #20 (exact RDF literals), #23 (whitepaper refresh), #24 (aggregate recursion edges), #25 (choice elements whose condition is derived late), #26 (global variables of aggregates), #27 (two guards), #28 (`#min`/`#max` over all terms), #30 (intervals everywhere), #31 (scopes of local variables), #32 (lost recursive-aggregate encoding).
- `mvn -q clean verify` is green on main: 949 tests in 53 specs, 97.6% line and 88.8% branch coverage.
- The whitepaper is up to date with these (0 overfull or underfull boxes, 0 warnings, 43 pages). Its timings were measured at `1c77c9f`; the ground programs of all 22 benchmark cases are unchanged since.

## Open issues

| # | Topic | Notes |
|---|---|---|
| 33 | Undefined arithmetic in one atom of a disjunctive head drops only that atom | wrong answers against gringo: `d(1). a(X) \| b(X/0) :- d(X).` |
| 34 | `#external a. [free] a :- a.` keeps `a` free | difference from clingo's default preprocessing; needs a decision |
| 29 | `#external` atom defined only by pruned instances | low, documented in the README; see below before trying again |
| 15 | Compare with clingo and DLV2 on ASP Competition instances | needs the solvers (see below) |
| 17 | Multi-shot solving | |
| 18 | Compile-time check of ASP text | |
| 21 | Pluggable back end for very large instances | |
| larsw/parsekek#1 | chainr1, error recovery, tokenizer | in the other repo |

### #29

Three attempts used a second grounding pass that only decides which external atoms are defined. Each failed review with new defects (quadratic time or memory, new errors, stack overflow, and in the last one wrong ground output), and the pass grew past 400 lines. It was set aside. An untested idea for another attempt: record what a rule defines during the normal grounding instead of in a second pass. The attempts are on the local branches `issue-29`, `issue-29b` and `issue-29c` of the machine they were made on; failing tests are on origin in `review-29-tests`, `review-29b-tests` and `review-29c-tests`.

## Branches on origin

- Safe to delete: `review-26-tests` and `review-27-tests` (their tests are on main, one test of the latter was dropped on purpose), `whitepaper-26`.
- Keep while #29 is open: the three `review-29*-tests` branches.

## Release 0.4.0 checklist

1. Re-read the paper once for 0.4.0 wording ("the fourth release").
2. Release notes: lead with the API and behaviour changes.
   - `Term.Abs` is new, which breaks exhaustive `when`.
   - Answer-set order changed for programs with facts (#22) and can change for conditional choices (#25).
   - Rules like `p(X) :- X = #count{a:q(X)}.` are now rejected as unsafe (#26); `Y = X+c` and `d(X+c)` now bind X.
   - Intervals follow gringo (#30); local variables of choice and aggregate elements are scoped per element (#31).
   - Strings order before function terms and `#min`/`#max` take every term (#28); `not` is rejected as a constant or function name.
   - Some programs are now rejected as recursion through a non-convex aggregate, or reach a value limit.
   - New: opt-in `pushDown`, `LiteralMapping`, `groundingThreads` / `--ground-threads`; `toGraph` writes `lang(...)`/`typed(...)` terms as literals.
3. Set the version to 0.4.0, tag `v0.4.0`, create the GitHub release with the whitepaper PDF and the zip, then bump to `0.5.0-SNAPSHOT`. The v0.3.0 release (`ac06e41`) is the template.

## Facts worth knowing

- Hamilton 20x20 on one thread varies a lot by seed (20-seed median 2.0 s, min 0.3 s, max 18.6 s). The default seed is a slow draw since #22 changed variable numbering. The paper headlines the median.
- The grounder has an imperative hot path on purpose. Everything else follows the functional style; errors use Arrow Either/Raise; absent results use Option, not nullable.
- Public API keeps its 0.3.0 JVM signatures (hidden `@Deprecated(level = HIDDEN)` overloads; `BinaryCompatibilitySpec` checks it). Internal API is marked `@KaspInternalApi`.
- Do not `mvn install` into `~/.m2`: it leaves a stale `io/kasp` snapshot that other builds can pick up.
- `java -jar kasp/target/kasp-*-cli.jar` breaks if an old CLI jar is still in `kasp/target`; `mvn clean` first.
- Whitepaper statements carried over from 0.3.0 and not re-measured: clingo `usc` on the covers, clingo 5.8.3 and the `handy` configuration, gringo and DLV2 grounding times, the AOT cache time.

## How the work was run

- Each issue: implementation agent in its own worktree (Opus at high effort for solver and grounder work, Sonnet for mechanical work), then an independent review agent (Opus, medium) with its own brute-force oracle and clingo, then merge only if the review is clean, otherwise fix first and re-review. Reviews push failing tests to `review-<n>-tests` instead of fixing.
- Agents must use `nice -n 19`, one JVM at a time with `-Xmx1g`, and the scratchpad directory for temporary files; the host has run out of memory.
- Run an independent review before every merge: fixers have reported success on changes that reviews then broke.
- clingo and DLV2 are not installed. clingo 5.6.2: `apt-get download gringo && dpkg -x gringo_*.deb root`, run with `LD_LIBRARY_PATH=root/usr/lib/x86_64-linux-gnu`. DLV2 2.1.2: static binary from the DLV2 site (academic, non-commercial licence; never commit it). Quirks: DLV2 has no `#const`, `#minimize` or lparse bounds; `-n=1` is ignored, use `-n 1`; clingo needs `-n 0` to prove an optimum. A full `scripts/benchmark.py` run takes about 25-40 minutes and needs a quiet machine.
- The project board is GitHub project 3 (`larsw`, "Board"). The `gh` token needs the `project` scope (`gh auth refresh -s read:project,project`, a browser device-code flow).

## Older problems seen in the #26 reviews (no issue filed yet)

- A negated aggregate is not decided from its bounds, so grounding can run forever or hit a cap where gringo finishes (`not #sum{..} <= 3`). Exists on main too.
- clingo 5.6.2 gives a wrong answer with default preprocessing in at least one case; use `--eq=0` when it disagrees with an oracle.
- gringo solves `X*2`, `-X` for an unbound X and kasp does not (rejected as unsafe).
