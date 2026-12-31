"""Reconstructing from a single failure. Exact tests on three real examples."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'islands'))
from island_sites import Caps, bits, graph, rows
from cubic import system


def closure(g, known):
    while True:
        add = sum(x for x in g if not x & known and (g[x] & known).bit_count() >= 2)
        if not add:
            return known
        known |= add


def check(g, bases, s, f):
    assert not s & f and all((g[x] & s) == 0 for x in bits(s))
    assert all(g[x] & s for x in g if not x & s)
    assert all((s & b).bit_count() == int(f != b) for b in bases)
    # Any star that is the only blocker of an axis has a doubly blocked pair.
    required = 0
    witnesses = []
    for x in bits(f):
        stars = g[x] & s
        required += stars.bit_count() == 1
        found = []
        for b in bases:
            if b & f or not b & stars:
                continue
            y, z = bits(b & ~stars)
            other = s & ~stars
            if (g[y] | g[z]) & other:
                found.append(b & ~stars)
        assert found
        if stars.bit_count() == 1:
            assert any(all(g[y] & ~stars & s for y in bits(pair)) for pair in found)
        witnesses.append(found[0])
    assert len(set(witnesses)) == 3
    assert (witnesses[0] | witnesses[1] | witnesses[2]).bit_count() >= 4
    known = closure(g, s)
    extra = closure(g, s | f)
    for x in bits(f):
        assert closure(g, s | x) == extra
    return s.bit_count(), required, len(g) - known.bit_count(), len(g) - extra.bit_count()


def run(name):
    g, bases, _ = system() if name == 'cubic39' else graph(name)
    assert not any(rows(g, bases))
    singles = {s:f for f in bases for s in rows(g, [b for b in bases if b != f])}
    records = {s:check(g, bases, s, f) for s, f in singles.items()}
    for label, selections in [('all', singles),
                              ('caps', {} if name == 'cubic39' else Caps(name).islands())]:
        if not selections:
            continue
        data = Counter(records[s] for s in selections)
        assert all(m == e == 0 for size, k, m, e in data)
        counts = {size:sum(v for (r, k, m, e), v in data.items() if r == size)
                  for size in sorted({t[0] for t in data})}
        unique = sum(v for (r, k, m, e), v in data.items() if k == 3)
        assert (counts, unique) == {
            ('ck31', 'all'): ({9:38, 10:4, 11:24}, 4),
            ('ck31', 'caps'): ({9:28, 10:4, 11:20}, 4),
            ('peres33', 'all'): ({10:192, 12:8}, 96),
            ('peres33', 'caps'): ({10:60, 12:4}, 36),
            ('cubic39', 'all'): ({12:1080, 15:16}, 240),
        }[name, label]
        print(name, label, len(selections), counts, 'three single blockers', unique)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for name in ('ck31', 'peres33', 'cubic39'):
        run(name)
