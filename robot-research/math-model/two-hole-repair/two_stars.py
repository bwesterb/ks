"""107w. The three-choice example and its location among flat patterns."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'matching-cuts'))
from nine_example import vector, product, add, cross, Z
from nine_small import Y


def perp(a, b):
    x, y, z = product(a, b)
    return add(add(x, y), z) == Z


def check():
    V = [vector(*v) for v in Y]
    g = vector(1, (-1, 1), (0, 1))  # t = (sqrt(5)-3)/2
    V += [g[i:]+g[:i] for i in range(3)]
    for i, j in enumerate((10, 6, 4), 13):
        V.append(cross(V[i], V[j]))
    s, n1, n2, n3 = V[12], V[16], V[17], V[18]
    x = cross(n1, n2)
    p = cross(s, x)
    q = cross(s, p)
    y = cross(n3, vector(1, 2, 3))
    z = cross(q, vector(3, 2, 1))
    d = cross(y, vector(5, 3, 7))
    V += [p, q, x, y, z, cross(x, p), cross(x, n1), cross(z, q), d, cross(y, d)]
    assert len(V) == 29
    A = [set() for v in V]
    for i, j in combinations(range(29), 2):
        assert cross(V[i], V[j]) != (Z, Z, Z)
        if perp(V[i], V[j]):
            A[i].add(j)
            A[j].add(i)
    B = [(i, j, k) for i, j, k in combinations(range(29), 3)
         if j in A[i] and k in A[i] & A[j]]
    rest = [(0, 2, 8), (0, 5, 11), (1, 3, 8), (2, 7, 9), (4, 15, 18),
            (6, 14, 17), (10, 13, 16), (12, 19, 20), (13, 14, 15)]
    hit = [(16, 21, 25), (19, 21, 24), (20, 23, 26), (22, 27, 28)]
    assert B == rest + hit
    r = Counter(i for b in B for i in b)
    assert Counter(r.values()) == {1: 19, 2: 10}
    assert all(A[i] & A[j] for i in range(29) if r[i] == 2 for j in A[i] if r[j] == 2)
    line = ' '.join(','.join(map(str, b)) for b in B)
    read = runpy.run_path(str(ROOT/'flat-data/check.py'))['read']
    recorded = (ROOT/'flat-data/flat13.txt').read_text().splitlines()[341]
    assert read(line, 13, 29) == read(recorded, 13, 29)

    def independent(S):
        return all(not (S & A[i]) for i in S)

    full = {0, 1, 7, 10, 15, 17, 19, 22, 23, 25}
    assert independent(full) and all(full.intersection(b) for b in B)
    S = {21, 22, 23}
    assert independent(S) and [b for b in B if S.intersection(b)] == hit
    assert [A[i] & set(range(21)) for i in sorted(S)] == [{16, 17, 19}, {18}, {20}]
    scores = Counter()
    for bits in range(1 << 16):
        sides = {i for i in range(16) if bits >> i & 1}
        if independent(sides):
            scores[sum(bool(sides.intersection(b)) for b in rest)] += 1
    assert max(scores) == 7
    print('line 342, independent sets by number hit', sorted(scores.items()))


if __name__ == '__main__':
    check()
