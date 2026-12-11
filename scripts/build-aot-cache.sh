#!/usr/bin/env bash
# Train a JDK 25 AOT cache for the kasp CLI, to cut the start-up time of each run.
#
#   scripts/build-aot-cache.sh [output]
#
#   output   cache file to write (default kasp/target/kasp.aot)
#
# The cache is trained with one run of docs/whitepaper/bench/coloring.lp -c n=1000. It works only
# with the exact JDK build and the exact jar it was made with, so rebuild it after either changes
# (mvn package, or a JDK update). Use it with scripts/kasp, which skips the cache when it is missing.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${1:-$ROOT/kasp/target/kasp.aot}"
BENCH="$ROOT/docs/whitepaper/bench/coloring.lp"

jars=("$ROOT"/kasp/target/kasp-*-cli.jar)
if [[ ! -f "${jars[-1]}" ]]; then
  echo "error: no CLI jar in kasp/target; build it first with: mvn -o -q package -DskipTests" >&2
  exit 1
fi
JAR="${jars[-1]}"

if ! command -v java >/dev/null 2>&1; then
  echo "error: java not found on the PATH; a JDK 25 is required" >&2
  exit 1
fi
major="$(java -version 2>&1 | sed -n 's/.*version "\([0-9]*\).*/\1/p' | head -n 1)"
if [[ -z "$major" || "$major" -lt 25 ]]; then
  echo "error: the AOT cache needs JDK 25 or later, but java -version reports ${major:-an unknown version}" >&2
  exit 1
fi

mkdir -p "$(dirname "$OUT")"
echo "Training $OUT with $(basename "$JAR") on JDK $major ..."
java -XX:AOTCacheOutput="$OUT" -jar "$JAR" "$BENCH" -c n=1000 >/dev/null
echo "Wrote $OUT ($(du -h "$OUT" | cut -f1))"
