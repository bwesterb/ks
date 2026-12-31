#!/bin/bash
# make-tables.sh [JOBS] : writes Seven1.lean ... Seven14.lean, Eighth1.lean ... Eighth5.lean and Ninth1.lean into the folder above this one.
# JOBS: 1 or 2 processes (default 2); the result does not depend on it.  Needs bash, g++ and python3 (standard library only).
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; jobs="${1:-2}"
[[ "$jobs" =~ ^[12]$ ]] || { echo "usage: make-tables.sh [1|2]" >&2; exit 2; }
for x in g++ python3; do command -v "$x" >/dev/null || { echo "make-tables.sh needs $x" >&2; exit 2; }; done
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
g++ -O2 -std=c++17 -ffp-contract=off -o "$tmp/search" "$here/search.cpp"
mkdir "$tmp/out"
nice python3 -X utf8 "$here/tables.py" "$tmp/search" "$here/.." "$tmp/out" "$jobs"
mv "$tmp"/out/*.lean "$here/.."
echo "tables written; compare with: cd .. && sha256sum -c tables/SHA256SUMS"
