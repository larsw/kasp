#!/usr/bin/env python3
"""Times kasp, clingo and DLV on the benchmark programs in docs/whitepaper/bench.

All systems solve the same program files. kasp and clingo set the constants with -c. DLV2 has
no #const, so it reads a copy of the program with the constants written in; the copy is made
before the clock starts. Each run is a fresh process, so the kasp times include the start of
the JVM; the first benchmark (a single fact) shows the start-up time of each system.

The table shows the median wall-clock time of the runs (default 3) and the result, which must
be the same for all systems: the number of answer sets, or the optimal cost. A disagreement is
marked in the table and makes the script exit with status 1.

Systems:
  kasp    the CLI jar in kasp/target, built with Maven if it is missing
  clingo  $CLINGO, or clingo on the PATH (Debian and Ubuntu: apt install gringo)
  dlv     $DLV, or dlv2 or dlv on the PATH (binaries: https://dlv.demacs.unical.it)

A system that is not installed is left out with a note on standard error.

--kasp NAME=COMMAND (repeatable) replaces the kasp column with one column per COMMAND, to compare
ways of running the CLI: a native binary (scripts/build-native-image.sh), JVM options or kasp
options such as -t 8. The program file and its options are appended to COMMAND:

  scripts/benchmark.py --systems kasp --kasp "jvm=java -jar path/to/cli.jar" --kasp native=kasp/target/kasp-native

The runs of all systems are interleaved (one run of each, then the next), so that a change in the
machine's speed during a benchmark affects them alike.

Warm mode (--warm N) changes only the kasp column. Instead of starting a JVM per run, one JVM
runs the benchmark N times (scripts/Warm.java, started with the Java source launcher), so the
JIT compiler has warmed up. Each run is timed inside the JVM around the CLI's run function:
JVM start-up, class loading of the jar's main and argument parsing are not included, reading
the program file and printing the answer sets are. The first run is dropped as warm-up, and
the table shows the median of the other N - 1 runs, labelled "kasp warm (ms)". clingo and DLV
remain cold, wall-clock processes, so the columns are not measured the same way. Without
--warm every system is run cold, as before.
"""

import argparse
import csv
import os
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "docs" / "whitepaper" / "bench"
WARM = ROOT / "scripts" / "Warm.java"
ENV = {**os.environ, "LC_ALL": "C"}


@dataclass(frozen=True)
class Case:
    label: str  # LaTeX; the Markdown label drops the math markup
    program: str | None  # file in BENCH, or None for a single fact
    models: int  # answer sets to compute, 0 for all
    consts: tuple[tuple[str, int], ...] = ()


CASES = [
    Case("start-up (a single fact)", None, 1),
    Case("closure, $n = 300$", "closure.lp", 1),
    Case("closure, $n = 1000$", "closure.lp", 1, (("n", 1000),)),
    Case("closure, $n = 2000$", "closure.lp", 1, (("n", 2000),)),
    Case("queens, $n = 8$, all", "queens.lp", 0),
    Case("queens, $n = 12$, all", "queens.lp", 0, (("n", 12),)),
    Case("queens, $n = 40$, first", "queens.lp", 1, (("n", 40),)),
    Case("queens, $n = 80$, first", "queens.lp", 1, (("n", 80),)),
    Case("coloring, $n = 1000$", "coloring.lp", 1, (("n", 1000),)),
    Case("coloring, $n = 5000$", "coloring.lp", 1, (("n", 5000),)),
    Case("coloring, $n = 20000$", "coloring.lp", 1, (("n", 20000),)),
    Case("hamilton, $6 \\times 6$", "hamilton.lp", 1),
    Case("hamilton, $10 \\times 10$", "hamilton.lp", 1, (("k", 10),)),
    Case("hamilton, $12 \\times 12$", "hamilton.lp", 1, (("k", 12),)),
    Case("hamilton, $14 \\times 14$", "hamilton.lp", 1, (("k", 14),)),
    Case("hamilton, $20 \\times 20$", "hamilton.lp", 1, (("k", 20),)),
    Case("cover, $n = 30$, optimal", "cover.lp", 1, (("n", 30),)),
    Case("cover, $n = 40$, optimal", "cover.lp", 1),
    Case("cover, $n = 45$, optimal", "cover.lp", 1, (("n", 45),)),
    Case("cover, $n = 50$, optimal", "cover.lp", 1, (("n", 50),)),
    Case("cover, $n = 55$, optimal", "cover.lp", 1, (("n", 55),)),
    Case("saturation, wheel with 8 spokes", "saturation.lp", 0, (("k", 8),)),
    Case("saturation, wheel with 201 spokes", "saturation.lp", 0, (("k", 201),)),
]


@dataclass(frozen=True)
class Outcome:
    """What a run found: the result, the number of answer sets, and the optimal cost."""

    result: str  # satisfiable, unsatisfiable or optimum
    models: int
    cost: str | None = None

    def key(self) -> tuple:
        """What all systems must agree on: an optimum's cost, otherwise the answer sets."""
        return (self.result, self.cost) if self.result == "optimum" else (self.result, self.models)


@dataclass(frozen=True)
class Run:
    wall: float  # seconds
    cpu: float  # user and system seconds
    rss_mb: float  # peak resident set size
    timed_out: bool
    outcome: Outcome | None  # None if the output could not be read
    error: str


def matches(pattern: str, text: str) -> list[str]:
    return re.findall(pattern, text, re.MULTILINE)


# The JDK 25 AOT cache (scripts/build-aot-cache.sh) is intentionally not used here: Table 7 measures a plain JVM start.
class Kasp:
    name, column = "kasp", "kasp"
    warm = 0  # runs in one JVM; 0 for a fresh process per run

    def __init__(self, warm: int = 0):
        self.warm = warm
        if warm:
            self.column = "kasp warm"
        jars = sorted((ROOT / "kasp" / "target").glob("kasp-*-cli.jar"))
        if not jars:
            subprocess.run(["mvn", "-q", "-pl", "kasp", "package", "-DskipTests"], cwd=ROOT, check=True)
            jars = sorted((ROOT / "kasp" / "target").glob("kasp-*-cli.jar"))
        self.jar = str(jars[-1])

    def version(self) -> str:
        java = subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.splitlines()[0]
        return f"{Path(self.jar).name} on {java}"

    def command(self, program: Path, case: Case, optimize: bool, consts: dict[str, int]) -> list[str]:
        defines = [arg for name, value in case.consts for arg in ("-c", f"{name}={value}")]
        arguments = [str(program), "-n", str(case.models), *defines]
        if self.warm:
            return ["java", "-cp", self.jar, str(WARM), str(self.warm), *arguments]
        return ["java", "-jar", self.jar, *arguments]

    def parse_warm(self, out: str) -> tuple[list[float], Outcome]:
        """The in-JVM times (seconds) of the runs, and the outcome of the last one (see Warm.java)."""
        times = [float(t) / 1000 for t in matches(r"^TIMES (.*)$", out)[0].split()]
        if matches(r"^STATUS (\d+)$", out)[0] != "0" or len(times) != self.warm:
            raise ValueError("a run failed")
        return times, self.parse(out)

    def parse(self, out: str) -> Outcome:
        models = int(matches(r"^Models: (\d+)$", out)[0])
        if "OPTIMUM FOUND" in out.splitlines():
            return Outcome("optimum", models, matches(r"^Optimization: (.+)$", out)[-1])
        return Outcome("satisfiable" if models > 0 else "unsatisfiable", models)


class KaspCommand(Kasp):
    """kasp started with a given command (--kasp), for example a native binary."""

    def __init__(self, spec: str):
        self.name, _, command = spec.partition("=")
        self.column = self.name
        self.prefix = shlex.split(command)
        if not self.name or not self.prefix:
            raise ValueError(f"--kasp needs NAME=COMMAND, not {spec!r}")

    def version(self) -> str:
        return shlex.join(self.prefix)

    def command(self, program: Path, case: Case, optimize: bool, consts: dict[str, int]) -> list[str]:
        defines = [arg for name, value in case.consts for arg in ("-c", f"{name}={value}")]
        return [*self.prefix, str(program), "-n", str(case.models), *defines]


class Clingo:
    name, column = "clingo", "clingo"

    def __init__(self, path: str):
        self.path = path

    def version(self) -> str:
        return subprocess.run([self.path, "--version"], capture_output=True, text=True).stdout.splitlines()[0]

    def command(self, program: Path, case: Case, optimize: bool, consts: dict[str, int]) -> list[str]:
        defines = [arg for name, value in case.consts for arg in ("-c", f"{name}={value}")]
        # clingo proves an optimum only when it may compute more than one model.
        return [self.path, str(program), "-n", "0" if optimize else str(case.models), *defines]

    def parse(self, out: str) -> Outcome:
        models = int(matches(r"^Models\s*:\s*(\d+)", out)[0])
        lines = out.splitlines()
        if "OPTIMUM FOUND" in lines:
            return Outcome("optimum", 1, matches(r"^Optimization\s*:\s*(.+)$", out)[-1].strip())
        if "UNSATISFIABLE" in lines:
            return Outcome("unsatisfiable", 0)
        if "SATISFIABLE" in lines:
            return Outcome("satisfiable", models)
        raise ValueError("no result line")


class Dlv:
    name, column = "dlv", "DLV2"

    def __init__(self, path: str):
        self.path = path

    def version(self) -> str:
        return subprocess.run([self.path, "--version"], capture_output=True, text=True).stdout.splitlines()[0]

    def command(self, program: Path, case: Case, optimize: bool, consts: dict[str, int]) -> list[str]:
        # With weak constraints, -n 1 computes one optimal answer set.
        return [self.path, "-n", str(case.models), str(written_in(program, consts))]

    def parse(self, out: str) -> Outcome:
        models = len(matches(r"^\{", out))
        lines = out.splitlines()
        if "OPTIMUM" in lines:
            return Outcome("optimum", 1, matches(r"^COST (\S+)@", out)[-1])
        if "INCOHERENT" in lines:
            return Outcome("unsatisfiable", 0)
        if models > 0:
            return Outcome("satisfiable", models)
        raise ValueError("no answer set and no INCOHERENT")


def constants(program: Path) -> dict[str, int]:
    """The defaults of the #const directives in a program."""
    return {name: int(value) for name, value in matches(r"^#const (\w+) = (-?\d+)\.", program.read_text())}


def written_in(program: Path, consts: dict[str, int]) -> Path:
    """A copy of the program without #const directives and with the constants replaced by their values."""
    copy = program.with_name(f"{program.stem}-{'-'.join(f'{k}{v}' for k, v in sorted(consts.items()))}.lp")
    if not copy.exists():
        def substitute(line: str) -> str:
            code, percent, comment = line.partition("%")
            for name, value in consts.items():
                code = re.sub(rf"\b{name}\b", str(value), code)
            return code + percent + comment

        lines = [substitute(line) for line in program.read_text().splitlines() if not line.startswith("#const")]
        copy.write_text("\n".join(lines) + "\n")
    return copy


def measure(command: list[str], timeout: float) -> tuple[float, float, float, bool, int, str, str]:
    """Runs a command once: wall-clock time, CPU time, peak memory, timeout, exit status, output."""
    start = time.perf_counter()
    process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, env=ENV)
    out, err, reaped = [], [], {}
    readers = [threading.Thread(target=lambda s=stream, b=buffer: b.append(s.read()))
               for stream, buffer in ((process.stdout, out), (process.stderr, err))]

    def reap():
        # wait4 reports the resources of this process alone, unlike getrusage(RUSAGE_CHILDREN).
        _, status, usage = os.wait4(process.pid, 0)
        reaped.update(end=time.perf_counter(), status=status, usage=usage)

    reaper = threading.Thread(target=reap)
    for thread in (*readers, reaper):
        thread.start()
    reaper.join(timeout)
    timed_out = reaper.is_alive()
    if timed_out:
        process.kill()
        reaper.join()
    for reader in readers:
        reader.join()
    process.returncode = os.waitstatus_to_exitcode(reaped["status"])
    usage = reaped["usage"]
    return (reaped["end"] - start, usage.ru_utime + usage.ru_stime, usage.ru_maxrss / 1024, timed_out,
            process.returncode, b"".join(out).decode(), b"".join(err).decode())


def run_warm(system: Kasp, program: Path, case: Case, timeout: float) -> list[Run]:
    """One JVM, system.warm runs: a Run per run, timed inside the JVM. A failure gives a single Run."""
    command = system.command(program, case, False, {})
    wall, cpu, rss, timed_out, status, out, err = measure(command, timeout)
    if timed_out:
        return [Run(wall, cpu, rss, True, None, "")]
    try:
        times, outcome = system.parse_warm(out)
    except (IndexError, ValueError) as e:
        return [Run(wall, cpu, rss, False, None, f"exit status {status}: {e}; {err.strip()[-300:]}")]
    # cpu and rss are those of the whole process, not of a single run.
    return [Run(t, cpu, rss, False, outcome, "") for t in times]


def run(system, program: Path, case: Case, optimize: bool, timeout: float) -> Run:
    consts = {**(constants(program)), **dict(case.consts)}
    command = system.command(program, case, optimize, consts)
    wall, cpu, rss, timed_out, status, out, err = measure(command, timeout)
    if timed_out:
        return Run(wall, cpu, rss, True, None, "")
    try:
        return Run(wall, cpu, rss, False, system.parse(out), "")
    except (IndexError, ValueError) as e:
        return Run(wall, cpu, rss, False, None, f"exit status {status}: {e}; {err.strip()[-300:]}")


def find(variable: str, *names: str) -> str | None:
    if os.environ.get(variable):
        return os.environ[variable]
    return next((path for path in map(shutil.which, names) if path), None)


def plain(label: str) -> str:
    return label.replace("$", "").replace("\\times", "x")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--runs", type=int, default=3, help="runs per benchmark and system (default 3)")
    parser.add_argument("--timeout", type=float, default=300, help="seconds per run (default 300)")
    parser.add_argument("--systems", default="kasp,clingo,dlv", help="comma-separated (default kasp,clingo,dlv)")
    parser.add_argument("--kasp", action="append", default=[], metavar="NAME=COMMAND",
                        help="run kasp with this command instead of java -jar, as its own column (repeatable)")
    parser.add_argument("--format", choices=("markdown", "latex"), default="markdown")
    parser.add_argument("--warm", type=int, metavar="N", default=0,
                        help="run kasp N times (at least 2) in one JVM and report the median of the runs after the first")
    parser.add_argument("--memory", action="store_true", help="add the peak resident memory of each system")
    parser.add_argument("--csv", type=Path, help="write every run to this CSV file")
    parser.add_argument("--only", metavar="REGEX", help="run only the benchmarks whose name matches")
    args = parser.parse_args()
    if args.warm == 1 or args.warm < 0:
        parser.error("--warm needs at least 2 runs: the first is dropped as warm-up")
    if args.warm and args.kasp:
        parser.error("--warm and --kasp cannot be combined")
    cases = [case for case in CASES if not args.only or re.search(args.only, plain(case.label))]

    available = {"kasp": lambda: Kasp(args.warm),
                 "clingo": lambda: (path := find("CLINGO", "clingo")) and Clingo(path),
                 "dlv": lambda: (path := find("DLV", "dlv2", "dlv")) and Dlv(path)}
    systems = []
    for name in args.systems.split(","):
        found = [KaspCommand(spec) for spec in args.kasp] if name == "kasp" and args.kasp else [available[name]()]
        for system in found:
            if system:
                systems.append(system)
                print(f"{system.name}: {system.version()}", file=sys.stderr)
            else:
                print(f"{name}: not found, left out", file=sys.stderr)

    rows, records, disagreements = [], [], 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "fact.lp").write_text("a.\n")
        for case in cases:
            # The copies for DLV are written into the temporary directory, not into BENCH.
            program = work / "fact.lp" if case.program is None else work / case.program
            if case.program is not None and not program.exists():
                shutil.copy(BENCH / case.program, program)
            optimize = ":~" in program.read_text()
            results = {system.name: [] for system in systems}

            def record(system, i: int, result: Run) -> None:
                records.append([plain(case.label), system.name, i + 1, f"{result.wall:.4f}", f"{result.cpu:.4f}",
                                f"{result.rss_mb:.1f}", result.timed_out,
                                *(astuple(result.outcome) if result.outcome else ("", "", "")), result.error])

            for system in systems:
                if getattr(system, "warm", 0):
                    runs = run_warm(system, program, case, args.timeout)
                    for i, result in enumerate(runs):
                        record(system, i, result)
                    results[system.name] = runs[1:] if len(runs) > 1 else runs  # the first run is warm-up
            cold = [system for system in systems if not getattr(system, "warm", 0)]
            for i in range(args.runs):
                for system in list(cold):
                    result = run(system, program, case, optimize, args.timeout)
                    results[system.name].append(result)
                    record(system, i, result)
                    if result.timed_out or result.outcome is None:
                        cold.remove(system)  # one failed run is enough
            for name, runs in results.items():
                print(f"  {plain(case.label)}: {name} {summary(runs, args.timeout)}", file=sys.stderr)
            outcomes = {name: runs[0].outcome for name, runs in results.items() if runs[0].outcome}
            agreed = len({outcome.key() for outcome in outcomes.values()}) <= 1
            if not agreed:
                disagreements += 1
                print(f"  DISAGREEMENT on {plain(case.label)}: {outcomes}", file=sys.stderr)
            rows.append((case, results, next(iter(outcomes.values()), None), agreed))

    print_table(rows, systems, args)
    if args.csv:
        with args.csv.open("w", newline="") as file:
            writer = csv.writer(file)
            writer.writerow(["benchmark", "system", "run", "wall_s", "cpu_s", "peak_rss_mib", "timed_out",
                             "result", "models", "cost", "error"])
            writer.writerows(records)
    return 1 if disagreements else 0


def astuple(outcome: Outcome) -> tuple:
    return outcome.result, outcome.models, outcome.cost or ""


def summary(runs: list[Run], timeout: float) -> str:
    if runs[-1].timed_out:
        return f"timeout after {timeout:g} s"
    if runs[-1].outcome is None:
        return f"error: {runs[-1].error}"
    return f"{statistics.median(r.wall for r in runs):.3f} s, {max(r.rss_mb for r in runs):.0f} MB"


def cell(runs: list[Run], timeout: float, latex: bool) -> str:
    if runs[-1].timed_out:
        return "timeout"
    if runs[-1].outcome is None:
        return "error"
    return f"{statistics.median(r.wall for r in runs) * 1000:,.0f}"


def memory(runs: list[Run]) -> str:
    return "--" if runs[-1].timed_out or runs[-1].outcome is None else f"{max(r.rss_mb for r in runs):,.0f}"


def print_table(rows, systems, args) -> None:
    latex = args.format == "latex"
    if not latex:
        header = ["Benchmark", "Answer sets", "Result", *(f"{s.column} (ms)" for s in systems),
                  *((f"{s.column} (MiB)" for s in systems) if args.memory else ())]
        print("| " + " | ".join(header) + " |")
        print("|---|---:|---|" + "---:|" * (len(header) - 3))
    for case, results, outcome, agreed in rows:
        models = "" if outcome is None else f"{outcome.models:,}"
        result = "" if outcome is None else (f"cost {outcome.cost}" if outcome.result == "optimum" else outcome.result)
        if not agreed:
            result += " (systems disagree)"
        times = [cell(results[s.name], args.timeout, latex) for s in systems]
        mems = [memory(results[s.name]) for s in systems] if args.memory else []
        cells = [case.label if latex else plain(case.label), models, result, *times, *mems]
        print(" & ".join(cells) + r" \\" if latex else "| " + " | ".join(cells) + " |")
    # How much slower kasp is, over the benchmarks that both systems solved; start-up excluded.
    for other in systems[1:] if systems and systems[0].name == "kasp" else []:
        ratios = [statistics.median(r.wall for r in results["kasp"]) / statistics.median(r.wall for r in results[other.name])
                  for case, results, _, _ in rows
                  if case.program is not None and all(not rs[-1].timed_out and rs[-1].outcome for rs in (results["kasp"], results[other.name]))]
        if ratios:
            print(f"kasp / {other.name}: geometric mean of the time ratios {ratio(statistics.geometric_mean(ratios))}, "
                  f"range {ratio(min(ratios))} to {ratio(max(ratios))}, over {len(ratios)} benchmarks", file=sys.stderr)


def ratio(x: float) -> str:
    return f"{x:,.1f}" if x >= 1 else f"{x:.2f}"


if __name__ == "__main__":
    sys.exit(main())
