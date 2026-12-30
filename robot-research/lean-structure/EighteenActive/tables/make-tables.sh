#!/bin/bash
# make-tables.sh [JOBS] : writes Certs1.lean ... Certs12.lean into the folder above this one, from cases.json.
# Needs bash, g++ and python3 (standard library only).  The result does not depend on JOBS (default 4) or on the machine.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; jobs="${1:-4}"
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || { echo "usage: make-tables.sh [JOBS]" >&2; exit 2; }
for x in g++ python3; do command -v "$x" >/dev/null || { echo "make-tables.sh needs $x" >&2; exit 2; }; done
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
g++ -O2 -std=c++17 -ffp-contract=off -o "$tmp/cert" "$here/cert.cpp"
mkdir "$tmp/out"
nice python3 -X utf8 "$here/tables.py" "$tmp/cert" "$here/cases.json" "$tmp/out" "$jobs"
mv "$tmp"/out/Certs*.lean "$here/.."
echo "tables written; compare with: cd .. && sha256sum -c tables/SHA256SUMS"
