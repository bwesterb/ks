"""097j. Maximum matching and one miss with at least one full basis."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'loose-thirteen'), str(ROOT/'flat-cost')]
from matching import cases
import choices


def clause_count(line, matching):
    B = [set(map(int, row.split(','))) for row in line.split()]
    weights = Counter(x for b in B for x in b)
    free = [sum(weights[i] == 1 for i in b) for b in B if not b.intersection(matching)]
    assert len(free) == 13-2*len(matching) and min(free) >= 1
    return sum(map(prod, combinations(free, len(free)-1)))


def check(program=None):
    sums = {}
    seen = set()
    for i, line, f, k, matchings in cases():
        if not f or k == 6:
            continue
        assert k in (4, 5) and i not in seen
        seen.add(i)
        rows = sum(clause_count(line, m) for m in matchings)
        s = sums.setdefault((k, f), Counter())
        s.update(patterns=1, matchings=len(matchings), rows=rows)
        if program:
            mode = '14' if k == 5 else '16'
            z, cap, _, n = choices.run(program, 'S 29 13 '+line+'\n',
                                       {'LEVEL': '-1', 'C7': mode}, 12000000, True)
            print(i, f, k, len(matchings), rows, z, cap, n, flush=True)
            if cap or n:
                raise RuntimeError('unresolved')
            s.update(conflicts=z)
    assert len(seen) == 45
    for key in sorted(sums):
        print('size and full', *key, dict(sums[key]))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        check()
    else:
        prefix = Path(sys.argv[1]).resolve()
        work = Path.home()/'tmp'
        work.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=work) as directory:
            check(choices.build(Path(directory), prefix))
