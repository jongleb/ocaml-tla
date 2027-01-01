#!/bin/sh
# Downloads the pinned TLC into the cache that ocaml-tla reads.
set -eu
version=1.8.0
# From the GitHub release metadata, 2027-01-01. The v1.8.0 assets are rebuilt
# in place, so a later download can stop matching this digest.
expected=${TLA2TOOLS_SHA256:-31fe0a81bb10c68f42b1a3fbfb9b3134122e866bfe6191869291b4d41a55191c}
directory=${XDG_CACHE_HOME:-$HOME/.cache}/ocaml-tla/tla2tools-$version
jar=$directory/tla2tools.jar

digest() {
  if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

if [ -f "$jar" ] && [ "$(digest "$jar")" = "$expected" ]; then
  echo "$jar"
  exit 0
fi
mkdir -p "$directory"
partial=$(mktemp "$directory/download.XXXXXX")
trap 'rm -f "$partial"' EXIT
curl --fail --silent --show-error --location --output "$partial" \
  "https://github.com/tlaplus/tlaplus/releases/download/v$version/tla2tools.jar"
actual=$(digest "$partial")
if [ "$actual" != "$expected" ]; then
  echo "digest mismatch: expected $expected, got $actual" >&2
  echo "The release was probably rebuilt. Review it, then set TLA2TOOLS_SHA256=$actual to accept it." >&2
  exit 1
fi
mv "$partial" "$jar"
echo "$jar"
