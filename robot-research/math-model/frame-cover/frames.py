"""Exact example frames for 062. Quaternion components are in x,y,z,w order."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'holonomy'))
from pentagons import sign, read, mul
from examples import dot


def frame(q):
    x, y, z, w = q
    l = sum(t*t for t in q)
    axes = [(l-2*(y*y+z*z), 2*(x*y+z*w), 2*(x*z-y*w)),
            (2*(x*y-z*w), l-2*(x*x+z*z), 2*(y*z+x*w)),
            (2*(x*z+y*w), 2*(y*z-x*w), l-2*(x*x+y*y))]
    for i, a in enumerate(axes):
        for j, b in enumerate(axes):
            assert sum(t*u for t, u in zip(a, b)) == l*l*(i == j)
    return [tuple((t, 0) for t in a) for a in axes]


def check(name, q, expected):
    axes = frame(q)
    rays, g = read(name+'.txt')
    bs = [(i, j, k) for i in range(len(rays)) for j in g[i] if j > i
          for k in g[i] & g[j] if k > j]
    labels = {}
    for i, x in enumerate(rays):
        for j, a in enumerate(axes):
            b = dot(a, x)
            s = sign(tuple(2*p-r for p, r in zip(mul(b, b), mul(dot(a, a), dot(x, x)))))
            assert s
            if s > 0:
                assert i not in labels
                labels[i] = j
    for i, j in combinations(labels, 2):
        assert j not in g[i] or labels[i] != labels[j]
    gaps = {i: sum(i in b for b in bs) for i in range(len(g)) if i not in labels}
    assert gaps == expected
    missed = [sum(all(labels.get(i) != j for i in b) for b in bs) for j in range(3)]
    assert min(missed) >= 1 and sum(gaps.values()) == sum(missed)
    print(name, q, gaps, missed)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    check('ck31', (6, 4, 4, 1), {0: 3})
    check('ck31', (10, 5, 3, 2), {15: 4})
    check('ck31', (3, 2, 2, 2), {8: 1, 19: 2})
    check('peres33', (7, 4, 2, 2), {24: 4})
