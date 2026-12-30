"""Optional census of the two one-dimensional bounds in 046b."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy
import sys
import counts
from backup import A, R, UNIT, ceil
from mixture import K, R1

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'threshold'))
component = runpy.run_path(str(root / 'threshold' / 'flat.py'))['component']
graphs = runpy.run_path(str(root / 'flat-data' / 'check.py'))['graphs']


def types(g):
    c = Counter()
    for part in g:
        for i, mask in enumerate(part):
            for j in range(i):
                if mask >> j & 1:
                    a, b = sorted([mask.bit_count()-1, part[j].bit_count()-1], reverse=True)
                    c[str(a)+str(b)] += 1
    return tuple(c[t] for t in counts.RAW)


def possible(lines, E):
    # Each line gives constant + e*E + b*M >= 0. Keep integral limits on M.
    low, high = 0, 2*E
    for constant, e, b in lines:
        c = constant+e*E
        if b > 0:
            low = max(low, ceil(-c, b))
        elif b < 0:
            high = min(high, c//(-b))
        elif c < 0:
            return False
    return low <= high


@lru_cache(None)
def compare(p, W, L, o, c):
    lines = []
    basic = 0
    for r in counts.RANGES:
        P = sum(k*counts.price(t, r) for t, k in zip(counts.RAW, c))
        basic = max(basic, ceil(UNIT-P+2*r*p, 2*(A+r)))
        for t in (-129284, 0, R):
            lines.append((P-2*t*p-UNIT, 2*(A+t), r-t))
        for t in (-2540, 0, R1):
            lines.append((17*P+16*122963*W+25*48530*o-50*t*p-25*UNIT,
                          50*(K+t), 17*(A+r)+8*446582-25*(K+t)))
    old = ceil(UNIT-2*A*W-79420*L, 2*A)
    direct = ceil(UNIT+116381*p+10*c[0]+5*c[1]+9008*c[2]
                  -299300*W-65092*L-27361*o, 416070)
    new = max(old, basic, direct)
    while not possible(lines, new):
        new += 1
    assert not possible(lines, new-1)
    return old, basic, direct, new


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for n in (29, 30):
        for T in (11, 12, 13, 14):
            rows = []
            for g in graphs(T, 3*T-n):
                W, L, odds = map(sum, zip(*(component(h) for h in g)))
                rows.append(compare(2*n-3*T, W, L, odds, types(g)))
            gain = Counter(d-a for a, b, c, d in rows)
            print(n, T, len(rows), 'minimum', min(row[-1] for row in rows),
                  'gains', dict(sorted(gain.items())),
                  'above 046', sum(d > b for a, b, c, d in rows),
                  'direct improves 029b', sum(c > a for a, b, c, d in rows))
