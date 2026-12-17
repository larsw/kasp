#!/usr/bin/env bash
# Compile the kasp CLI jar into a GraalVM native executable, to cut the start-up time of each run.
#
#   scripts/build-native-image.sh [output [native-image option...]]
#
#   output   executable to write (default kasp/target/kasp-native)
#
# Further arguments go to native-image, to try other settings, for example:
#
#   scripts/build-native-image.sh kasp/target/kasp-native-O3 -O3 -march=native
#
# native-image is taken from $GRAALVM_HOME if set, otherwise from the PATH; it needs GraalVM for
# JDK 25, a C compiler and the zlib headers. The CLI needs no reflection or resource configuration
# (kotlin-reflect serves only the object mapping of the library, which the CLI does not use).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${1:-$ROOT/kasp/target/kasp-native}"
[[ $# -gt 0 ]] && shift

jars=("$ROOT"/kasp/target/kasp-*-cli.jar)
if [[ ! -f "${jars[-1]}" ]]; then
  echo "error: no CLI jar in kasp/target; build it first with: mvn -o -q package -DskipTests" >&2
  exit 1
fi
JAR="${jars[-1]}"

NATIVE_IMAGE="${GRAALVM_HOME:+$GRAALVM_HOME/bin/}native-image"
if ! command -v "$NATIVE_IMAGE" >/dev/null 2>&1; then
  echo "error: $NATIVE_IMAGE not found; set GRAALVM_HOME to a GraalVM for JDK 25" >&2
  exit 1
fi

mkdir -p "$(dirname "$OUT")"
echo "Compiling $OUT from $(basename "$JAR") ..."
# The encoding of file names and command-line arguments is fixed when the image is built, from the
# locale of the build: without a UTF-8 locale here, the executable cannot open non-ASCII file names.
LC_ALL=C.UTF-8 "$NATIVE_IMAGE" -jar "$JAR" -o "$OUT" "$@"
echo "Wrote $OUT ($(du -h "$OUT" | cut -f1))"
