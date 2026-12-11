#!/usr/bin/env bash
# Times the command-line solver on the benchmark programs in docs/whitepaper/bench.
#
#   scripts/benchmark.sh [runs]
#
#   runs   number of runs per benchmark (default 3); the table shows the median
#
# Builds the CLI jar first if it is missing. Each run is a fresh JVM, so the times include
# JVM start-up and class loading; the first row (a one-fact program) shows that share.
# Output: a Markdown table on standard output.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/.."
RUNS="${1:-3}"
JAR=$(ls kasp/target/kasp-*-cli.jar 2>/dev/null | head -1 || true)
if [[ -z "$JAR" ]]; then
  mvn -q -pl kasp package -DskipTests >&2
  JAR=$(ls kasp/target/kasp-*-cli.jar | head -1)
fi
BENCH=docs/whitepaper/bench

# name | program | options
CASES=(
  "start-up (one fact)|-|-n 1"
  "closure, n = 300|closure.lp|-n 1"
  "closure, n = 1000|closure.lp|-n 1 -c n=1000"
  "queens, n = 8, all|queens.lp|-n 0"
  "queens, n = 12, all|queens.lp|-n 0 -c n=12"
  "queens, n = 40, first|queens.lp|-n 1 -c n=40"
  "queens, n = 80, first|queens.lp|-n 1 -c n=80"
  "coloring, n = 1000|coloring.lp|-n 1 -c n=1000"
  "coloring, n = 5000|coloring.lp|-n 1 -c n=5000"
  "hamilton, 6 x 6|hamilton.lp|-n 1"
  "hamilton, 10 x 10|hamilton.lp|-n 1 -c k=10"
  "hamilton, 14 x 14|hamilton.lp|-n 1 -c k=14"
  "cover, n = 30, optimal|cover.lp|-n 1 -c n=30"
  "cover, n = 40, optimal|cover.lp|-n 1"
  "cover, n = 45, optimal|cover.lp|-n 1 -c n=45"
  "saturation, wheel 8|saturation.lp|-n 0 -c k=8"
  "saturation, wheel 201|saturation.lp|-n 0 -c k=201"
)

median() { sort -n | awk '{ a[NR] = $1 } END { print a[int((NR + 1) / 2)] }'; }

echo "| Benchmark | Answer sets | Result | Time (s) |"
echo "|---|---:|---|---:|"
for case in "${CASES[@]}"; do
  IFS='|' read -r name file options <<< "$case"
  times=()
  for ((i = 0; i < RUNS; i++)); do
    start=$(date +%s%N)
    if [[ "$file" == "-" ]]; then
      out=$(echo "a." | java -jar "$JAR" $options)
    else
      # shellcheck disable=SC2086  # options are split on purpose
      out=$(java -jar "$JAR" "$BENCH/$file" $options)
    fi
    end=$(date +%s%N)
    times+=("$(( (end - start) / 1000000 ))")
  done
  models=$(grep -E '^Models:' <<< "$out" | awk '{ print $2 }')
  result=$(grep -E '^(SATISFIABLE|UNSATISFIABLE)$' <<< "$out")
  optimum=$(grep -E '^Optimization:' <<< "$out" | tail -1 | awk '{ print "cost " $2 }' || true)
  ms=$(printf '%s\n' "${times[@]}" | median)
  printf '| %s | %s | %s | %s |\n' "$name" "$models" "${optimum:-$result}" "$(awk -v ms="$ms" 'BEGIN { printf "%.2f", ms / 1000 }')"
done
