"""Count the reduced diagrams of 094e and compare with the incidence list."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import tally


def shapes():
    # Path size and number of ends to decorate. The ends cannot be adjacent.
    paths = [(n, a) for n in range(1, 12) for a in range(min(2, n-1)+1)]
    for p in combinations_with_replacement(paths, 3):
        cycle = 13 - sum(n+2*a for n, a in p)
        if cycle in (0, 5, 6, 7, 8, 9) and p.count((1, 0)) <= 2:
            yield p, cycle


def reduce_shape(line):
    b = [set(map(int, x.split(','))) for x in line.split()]
    d = [{j for j, y in enumerate(b) if i != j and x & y} for i, x in enumerate(b)]
    full = {i for i in range(len(b)) if len(d[i]) == 3}
    left = set(range(len(b)))
    for i in full:
        leaves = sorted(j for j in d[i] if len(d[j]) == 1)
        assert len(leaves) >= 2
        left.difference_update(leaves[:2])
    d = [v & left for v in d]
    paths, cycle = [], 0
    while left:
        nodes = {min(left)}
        for _ in range(len(b)):
            nodes = nodes.union(*(d[j] for j in nodes))
        left -= nodes
        if all(len(d[j]) == 2 for j in nodes):
            assert not cycle
            cycle = len(nodes)
        else:
            paths.append((len(nodes), len(nodes & full)))
    return tuple(sorted(paths)), cycle


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[1]/'flat-data'/'flat13.txt'
    actual = [reduce_shape(line) for line in source.read_text().splitlines()
              if tally.group(line) in ('remaining 000', 'remaining 001')]
    assert Counter(actual) == Counter(shapes())
    print('Total', len(actual))
    for k, v in sorted(Counter((sum(a for n, a in p), c) for p, c in actual).items()):
        print('full', k[0], 'cycle', k[1], 'count', v)
