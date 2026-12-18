# Handoff

State of the project when work stopped on 2026-12-18, and how to continue. Delete or rewrite this file when it is stale.

## Where things stand

- `main` is at the whitepaper update for 0.4.0, pushed. POMs say `0.4.0-SNAPSHOT`. **0.4.0 is not tagged or released.** The whitepaper already calls it the fourth release.
- Merged and closed since 0.3.0: #10, #11, #12 (Hamiltonian search), #13 (native-image script), #14 (parallel grounding, `--ground-threads`), #16 (pools, `|X|`, `#include`, `#program`, `#external`, recursive convex aggregates), #19 and #22 (selection and join push-down, opt-in), #20 (exact RDF literals, `LiteralMapping.Exact`), #23 (whitepaper refresh), #24 (aggregate recursion edges).
- `mvn -q clean verify` is green on main: 874 tests in 41 specs (one skipped on purpose, see #25).

## In flight: #26

Issue #26: `p(X) :- dom(X), X = #count{a : q(X); b : q(X)}. q(1). dom(1..2).` derives `p(2)` (wrong). Root cause: the planner treated `X = #agg{..}` as assigning X even when X also occurs in the elements.

- Fix is on origin branch `issue-26-aggregate-globals` (4 commits, head `ef72047`), **not merged**, issue still open.
- An independent review was started and may not have finished. Its brief: acceptance regression (programs clingo 5.6.2 accepts but the branch now rejects as unsafe), correct-on-main-wrong-on-branch (must be 0), performance, parallel-grounding output, push-down. If it pushed failing tests they are on `review-26-tests`.
- Standing instruction: merge #26 only if the review is clean. If the review is missing, rerun it (see "How the work was run"). If it finds problems, fix them first.
- After the merge: close #26, set its card to Done, and update `docs/whitepaper/whitepaper.tex` where it lists #26 as open: lines about 213, 1086, 1646, 1974-1984 (Known defects), 2027-2030 (Future Work), 2063, 2068. Keep #25 as the one open defect. Rebuild with `scripts/build-whitepaper.sh`; the build must stay at 0 overfull/underfull boxes and 0 warnings. The writing passes (humanizer, report-copyedit, report-review) are required for any whitepaper text change.

## Open issues

| # | Topic | Notes |
|---|---|---|
| 26 | Aggregate `=` global variable | see above |
| 25 | Bodyless choice rule instantiated before its condition atom is derived | pre-dates 0.3.0; failing test is `xtest` in OracleSpec; fix idea in the issue (ground each element as `{p} :- B, c` semi-naively; also removes a quadratic cost added by #24) |
| 15 | Compare with clingo and DLV2 on ASP Competition instances | needs the solvers (see below) |
| 17 | Multi-shot solving | |
| 18 | Compile-time check of ASP text | |
| 21 | Pluggable back end for very large instances | |
| larsw/parsekek#1 | chainr1, error recovery, tokenizer | in the other repo |

## Branches on origin

- Safe to delete: `feat/native-image`, `feat/parallel-grounder`, `fix-20-remote-literals`, `issue-20-rdf-datatypes`, `issue-22-join-pushdown`, `issue-23-bench`, `issue-23-whitepaper`, `issue-24-aggregate-extras`, `review-20-tests`. All are merged.
- Keep until the issues are fixed: `review-24-tests` (failing test for #25), `review-24b-tests` (failing test for #26, already cherry-picked into the #26 branch).
- Pending: `issue-26-aggregate-globals`, and `review-26-tests` if it exists.

## Release 0.4.0 checklist

1. Merge #26 (above).
2. Release notes: lead with the API and behaviour changes: `Term.Abs` breaks exhaustive `when` over `Term`; answer-set order changed for programs with facts (facts share the solver's constant-true variable, #22); rules like `p(X) :- X = #count{a:q(X)}.` are now rejected as unsafe (#26); new opt-in `pushDown`; new `LiteralMapping`; `groundingThreads` / `--ground-threads`; `toGraph` now writes `lang(...)`/`typed(...)` terms as literals.
3. Set the version to 0.4.0, tag `v0.4.0`, create the GitHub release with the whitepaper PDF and the zip, then bump to `0.5.0-SNAPSHOT`. The v0.3.0 release (`ac06e41`) is the template.
4. The whitepaper title page and text say "kasp 0.4.0".

## Facts worth knowing

- Hamilton 20x20 on one thread varies a lot by seed (20-seed median 2.0 s, min 0.3 s, max 18.6 s). The default seed is a slow draw since #22 changed variable numbering. The paper headlines the median.
- The grounder has an imperative hot path on purpose. Everything else follows the functional style; errors use Arrow Either/Raise; absent results use Option, not nullable.
- Public API keeps its 0.3.0 JVM signatures (hidden `@Deprecated(level = HIDDEN)` overloads; `BinaryCompatibilitySpec` checks it). Internal API is marked `@KaspInternalApi`.
- Do not `mvn install` into `~/.m2`: it leaves a stale `io/kasp` snapshot that other builds can pick up.
- `java -jar kasp/target/kasp-*-cli.jar` breaks if an old CLI jar is still in `kasp/target`; `mvn clean` first.
- Whitepaper statements carried over from 0.3.0 and not re-measured: clingo `usc` on the covers, clingo 5.8.3 and the `handy` configuration, gringo and DLV2 grounding times, the AOT cache time.

## How the work was run

- Each issue: implementation agent in its own worktree (Opus at high effort for solver and grounder work, Sonnet for mechanical work), then an independent review agent (Opus, medium) with its own brute-force oracle and clingo, then merge only if the review is clean, otherwise fix first and re-review. Reviews push failing tests to `review-<n>-tests` instead of fixing.
- Agents must use `nice -n 19`, one JVM at a time, and the scratchpad directory for temporary files.
- clingo and DLV2 are not installed. clingo 5.6.2: `apt-get download gringo && dpkg -x gringo_*.deb root`, run with `LD_LIBRARY_PATH=root/usr/lib`. DLV2 2.1.2: static binary from the DLV2 site (academic, non-commercial licence; never commit it). Quirks: DLV2 has no `#const`, `#minimize` or lparse bounds; `-n=1` is ignored, use `-n 1`; clingo needs `-n 0` to prove an optimum. A full `scripts/benchmark.py` run takes about 25-40 minutes and needs a quiet machine.
- The project board is GitHub project 3 (`larsw`, "Board"). The `gh` token needs the `project` scope (`gh auth refresh -s read:project,project`, a browser device-code flow).
