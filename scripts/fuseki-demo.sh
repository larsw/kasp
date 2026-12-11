#!/usr/bin/env bash
# Map coloring over RDF: starts an embedded Fuseki server with the countries of South America
# and their borders, lets kasp color the map via SPARQL, and writes the coloring back as triples.
#
#   scripts/fuseki-demo.sh                 run once and print the coloring
#   scripts/fuseki-demo.sh --serve         keep Fuseki running on http://localhost:3030/geo
#   scripts/fuseki-demo.sh --serve --port 3031
#
# The demo's sources are in kasp-rdf/src/test/kotlin/io/kasp/rdf/demo; the data is
# kasp-rdf/src/test/resources/south-america.ttl.
set -euo pipefail

cd "$(dirname "$0")/.."
CP_FILE=kasp-rdf/target/demo.classpath
mvn -q -B -DskipTests -pl kasp-rdf -am test-compile dependency:build-classpath \
  -Dmdep.includeScope=test -Dmdep.outputFile="$PWD/$CP_FILE" >&2
CP="kasp-rdf/target/test-classes:kasp-rdf/target/classes:kasp/target/classes:$(cat "$CP_FILE")"
exec java -cp "$CP" io.kasp.rdf.demo.MapColoringDemoKt "$@"
