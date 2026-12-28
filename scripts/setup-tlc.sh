#!/bin/sh
# Downloads the pinned TLC into the cache that ocaml-tla reads.
set -eu
version=1.8.0
# From the GitHub release metadata, 2026-12-28. The v1.8.0 assets are rebuilt
# in place, so a later download can stop matching this digest.
expected=${TLA2TOOLS_SHA256:-660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8}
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
