"""081e. Exact example counts for the two pentagon shapes."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def pentagons(V):
    adj = [{j for j, y in enumerate(V) if not dot(x, y)} for x in V]
    for r in range(len(V)):
        for i, j in combinations(sorted(x for x in adj[r] if x > r), 2):
            for t in (x for x in adj[i] if x > r and x != j):
                for s in (x for x in adj[j] & adj[t] if x > r and x != i):
                    yield r, i, t, s, j


def row(V, w):
    R = [V[x] for x in w]
    return tuple(F(dot(x, y)**2, dot(x, x)*dot(y, y))
                 for x, y in zip(R[-1:]+R[:-1], R[1:]+R[:1]))


def canonical(t):
    return min(u[i:]+u[:i] for u in (t, t[::-1]) for i in range(len(u)))


def main():
    p = Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    V = []
    for line in p.read_text().splitlines()[1:]:
        data = tuple(map(int, line.split()))
        assert len(data) == 6 and not any(data[1::2])
        V.append(data[::2])
    assert len(V) == 31
    shapes = Counter(canonical(row(V, w)) for w in pentagons(V))
    a = canonical((F(1, 4), F(1, 3), F(1, 2), F(1, 2), F(1, 3)))
    b = canonical((F(1, 9), F(1, 4), F(2, 3), F(2, 3), F(1, 4)))
    assert shapes[a] == shapes[b] == 12
    counts = Counter()
    for t, m in shapes.items():
        counts[sum(4*x in (1, 2, 3) for x in t)] += m
    assert counts == {0:14, 1:32, 2:12, 3:12}
    print(sorted(counts.items()))


if __name__ == '__main__':
    main()
