"""097h. Locate the clauses that require extra pairs inside six-edge matchings."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'loose-thirteen'))
from tally import group


def matchings(bases):
    homes = {}
    for i, b in enumerate(bases):
        for x in b:
            homes.setdefault(x, set()).add(i)
    for m in combinations((x for x in homes if len(homes[x]) == 2), 6):
        if len(set().union(*(homes[x] for x in m))) == 12:
            yield sorted(m)


def check():
    stats = Counter()
    rows = (HERE.parent/'flat-data/flat13.txt').read_text().splitlines()
    for i, line in enumerate(rows, 1):
        if group(line) not in ('remaining 000', 'remaining 001'):
            continue
        b = [set(map(int, x.split(','))) for x in line.split() if ',' in x]
        assert len(b) == 13
        full = any(sum(bool(u & v) for u in b) == 4 for v in b)
        needed = list(matchings(b))
        stats[full, len(needed)] += 1
        if needed:
            print(i, 'full' if full else 'path', len(needed),
                  *[','.join(map(str, m)) for m in needed])
    for f in (False, True):
        s = {k: v for (e, k), v in stats.items() if e == f}
        print('full' if f else 'path', sorted(s.items()),
              'matchings', sum(k*v for k, v in s.items()))
    assert sum(stats.values()) == 78


if __name__ == '__main__':
    check()
