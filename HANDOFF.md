# Handoff

State of the project when work stopped on 2026-12-21, and how to continue. Delete or rewrite this file when it is stale.

## Where things stand

- **0.6.0 is released** (tag `v0.6.0`, GitHub release with the whitepaper PDF and the zip). POMs say `0.7.0-SNAPSHOT`.
- Merged and closed since 0.3.0: #10, #11, #12 (Hamiltonian search), #13 (native-image script), #14 (parallel grounding, `--ground-threads`), #17 (multi-shot solving: `AspSession`; stage 1 in 0.5.0, stages 2 to 4 in 0.6.0), #16 (pools, `|X|`, `#include`, `#program`, `#external`, recursive convex aggregates), #19 and #22 (selection and join push-down, opt-in), #20 (exact RDF literals), #23 (whitepaper refresh), #24 (aggregate recursion edges), #25 (choice elements whose condition is derived late), #26 (global variables of aggregates), #27 (two guards), #28 (`#min`/`#max` over all terms), #30 (intervals everywhere), #31 (scopes of local variables), #32 (lost recursive-aggregate encoding), #33 (undefined arithmetic in heads and choice bounds), #34 (choices that gringo treats as loops, for external atoms).
- `mvn -q clean verify` is green on main: 1061 tests (944 kasp, 75 kasp-rdf, 42 kasp-check); the core has 97.8% line and 89.4% branch coverage (kasp-check not measured).
- The whitepaper is up to date with these (0 overfull or underfull boxes, 0 warnings, 43 pages). Its timings were measured at `1c77c9f`; the ground programs of all 22 benchmark cases are unchanged since.

## Open issues

| # | Topic | Notes |
|---|---|---|
| 29 | `#external` atom defined only by pruned instances | low, documented in the README; see below before trying again |
| 15 | Compare with clingo and DLV2 on ASP Competition instances | needs the solvers (see below) |
| 18 | Compile-time check of ASP text | **done**: stages 1-3 are merged (`kasp-check`, a K2 compiler plug-in, modules only): syntax, unsafe rules, arity, columns, schema, navigation, `KASP_MAPPING`, simple `session.add { }` increments. Left out: the known source functions (`fromTable`, ...) stay escapes; optional stage 4 (test-time `checkModule`) not built. Known gap: a `for` loop that uses the module counts as an escape (checks missed, no false errors). Kasp core bugs found, not filed: map input of an entity (schema arity 2, facts arity 3); `Mapper.Default` cache dependence for self-referring `@EmbeddedId`; `intArrayOf` input crashes in reflection. See [docs/compile-time-check.md](docs/compile-time-check.md) |
| 21 | Pluggable back end for very large instances | |

### #29

Three attempts used a second grounding pass that only decides which external atoms are defined. Each failed review with new defects (quadratic time or memory, new errors, stack overflow, and in the last one wrong ground output), and the pass grew past 400 lines. It was set aside. An untested idea for another attempt: record what a rule defines during the normal grounding instead of in a second pass. The attempts are on the local branches `issue-29`, `issue-29b` and `issue-29c` of the machine they were made on; failing tests are on origin in `review-29-tests`, `review-29b-tests` and `review-29c-tests`.

## Branches on origin

- Besides `main`, only `review-29-tests`, `review-29b-tests` and `review-29c-tests` (failing tests for #29). Keep them while #29 is open.

## How to release

1. Re-read the whitepaper for the version wording, and measure again what has changed.
2. Set the version in the four POMs (parent, kasp, kasp-rdf, kasp-check), run `mvn clean verify` and `scripts/build-whitepaper.sh --clean`, commit `Release X.Y.Z`, tag `vX.Y.Z` (annotated, "kasp X.Y.Z"), push both.
3. Create the GitHub release with `kasp-X.Y.Z-whitepaper.pdf` and `kasp-X.Y.Z.zip` (`git archive --format=zip --prefix=kasp-X.Y.Z/ vX.Y.Z`). The notes lead with API and behaviour changes.
4. **Always** move the POMs to the next `-SNAPSHOT` version straight after the release, commit and push.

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
