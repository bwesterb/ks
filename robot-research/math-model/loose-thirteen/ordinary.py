"""094f. Types of pairs of ordinary rays on the remaining incidence list."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import tally


def rows():
    path = Path(__file__).resolve().parents[1]/'flat-data'/'flat13.txt'
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if tally.group(line) not in ('remaining 000', 'remaining 001'):
            continue
        b = [set(map(int, x.split(','))) for x in line.split() if ',' in x]
        h = [{j for j, v in enumerate(b) if u & v and i != j}
             for i, u in enumerate(b)]
        z = [(i, j) for i in range(len(b)) for j in h[i] if i < j]
        assert len(b) == 13 and len(z) == 10
        adj = {x: {y for y in z if x != y and set(x) & set(y)} for x in z}
        types = Counter()
        for x, y in combinations(z, 2):
            # A common neighbour or a three-edge path forbids an extra contact.
            if y in adj[x] or adj[x] & adj[y] or any(adj[t] & adj[y] for t in adj[x]):
                continue
            types[tuple(sorted((len(adj[x]), len(adj[y]))))] += 1
        yield i, max(map(len, h)) == 3, types


if __name__ == '__main__':
    data = list(rows())
    assert len(data) == 78
    for full in [False, True]:
        candidates = [c for _, flag, c in data if flag == full]
        allpairs = sum(candidates, Counter())
        def count(c):
            return sum(k for (x, y), k in c.items() if y > 2 or x+y > 3)
        print('full' if full else 'path', len(candidates), sorted(allpairs.items()))
        print('removed', count(allpairs), 'of', sum(allpairs.values()),
              'in', sum(count(c) > 0 for c in candidates), 'patterns')
