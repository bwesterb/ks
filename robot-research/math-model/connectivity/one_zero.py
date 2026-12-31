"""051s. Exact tests of one extra common perpendicular at the pointed twenty."""
import json
from collections import Counter

from five_additions import Search, bases, bits, canonical, colourings, ex


def zeros(g):
    triples = bases(g)
    return tuple(i for i, adj in enumerate(g)
                 if not next(colourings(g, triples, 1 << i, adj), None))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rays = [canonical([tuple(x) for x in r])
            for r in json.loads(ex.SOURCE.read_text())['rays']]
    case = Search(rays)
    assert zeros(case.g) == (19,)
    assert set(bits(case.g[19])) == {8, 10, 15, 18}
    assert len(case.initial) == 79
    counts = Counter(zeros(case.graph([x])) for x in case.initial)
    assert counts == {(19,): 79}
    print('Forced zero sets after adding a common perpendicular', dict(counts))
