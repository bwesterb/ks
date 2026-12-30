#!/usr/bin/env bash
# Run all numerical checks in 042c, including the needed tangent checks of 040c.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B counts.py
(
    cd ../turn-count
    python3 -B - <<'PY'
import check_tangent_matrix as m
if not __debug__:
    raise SystemExit('Run with assertions enabled')
m.TARGET = m.F(15850, 18000)
m.verify(1)
m.verify(-1)
PY
    sed 's/{1,1,2,0,1050,445200}/{1,1,2,0,1050,444750}/' check_tangent.cpp > "$work/centre.cpp"
    grep -Fq '{1,1,2,0,1050,444750}' "$work/centre.cpp"
    g++ -std=c++17 -O3 -march=native "$work/centre.cpp" -o "$work/centre"
    python3 -B sample_tangent.py | "$work/centre"
)
g++ -std=c++17 -O3 -march=native paired.cpp -o "$work/private"
python3 -B samples.py | "$work/private"
