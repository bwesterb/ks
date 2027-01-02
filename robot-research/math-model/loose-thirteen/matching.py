"""094h. Maximum matchings on the 78 incidence patterns from 094e."""
from collections import Counter
from itertools import combinations
from pathlib import Path

from tally import group


def find(line):
    b = [set(map(int, x.split(','))) for x in line.split()]
    assert len(b) == 13
    homes = {x: {i for i, t in enumerate(b) if x in t} for x in set.union(*b)}
    ordinary = [x for x in sorted(homes) if len(homes[x]) == 2]
    adj = [{j for j, t in enumerate(b) if j != i and t & s}
           for i, s in enumerate(b)]
    centers = [i for i, a in enumerate(adj) if len(a) == 3]
    left = set(range(13))
    for i in centers:
        p, q, *_ = sorted(j for j in adj[i] if len(adj[j]) == 1)
        assert {i, p, q} <= left
        left -= {i, p, q}
    odd = 0
    while left:
        component = {min(left)}
        while (new := set.union(*(adj[i] for i in component)) & left) - component:
            component |= new
        assert all(len(adj[i] & component) <= 2 for i in component)
        left -= component
        odd += len(component) % 2

    for k in range(6, 0, -1):
        choices = [m for m in combinations(ordinary, k)
                   if len(set.union(*(homes[x] for x in m))) == 2*k]
        if choices:
            assert 13-2*k == len(centers)+odd
            return len(centers), k, choices
    raise AssertionError


def cases():
    source = Path(__file__).resolve().parents[1]/'flat-data/flat13.txt'
    for i, line in enumerate(source.read_text().splitlines(), 1):
        if group(line) in ('remaining 000', 'remaining 001'):
            yield i, line, *find(line)


if __name__ == '__main__':
    data = Counter()
    for i, line, f, k, choices in cases():
        print(i, f, k, len(choices))
        data[f, k] += 1
    assert sum(data.values()) == 78
    for f in range(4):
        print('full', f, 'counts for 6,5,4', *(data[f,k] for k in (6,5,4)))
