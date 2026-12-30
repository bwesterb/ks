"""Verify the exceptional configurations and sharpness in exact arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


def ray(x, y, z):
    a = gcd(x, y, z)
    if next(k for k in (x, y, z) if k) < 0:
        a = -a
    return x//a, y//a, z//a


def turn(x, y):
    return -y, x


def sqrtq(q):
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    assert Q(a*a, b*b) == q
    return a, b


def realise(state, extra):
    axes = [(1, 0), (-1, 1), (-1, -2)]
    V = {(0, 0, 1)}
    for p in axes:
        for _ in range(4):
            V.add(ray(*p, 1))
            p = turn(*p)
    if extra:
        axes.append((3, 1))
    lines = [d for p in axes for d in (p, turn(*p))]
    V.update(ray(*p, 0) for p in lines)
    assert len(V) == 19 + 2*extra
    for l, X, cost in state:
        x, y = lines[l]
        norm = x*x+y*y
        a, b = sqrtq(Q(X)/norm)
        pair = {ray(x*a, y*a, b), ray(-x*b, -y*b, a*norm)}
        assert len(pair) == 2 and len(pair - V) == cost
        V.update(pair)
    return V


CK = tuple((l, X, 2 if l < 2 else 1) for l in range(4)
           for X in ((Q(1, 4), 4) if l < 2 else (Q(1, 2), 2)))
H = ((0, 4, 2), (1, Q(1, 4), 2), (3, 2, 1),
     (6, Q(2, 5), 2), (6, Q(5, 2), 2), (7, Q(5, 2), 2))


def rotations(state):
    for _ in range(4):
        yield tuple(sorted(state))
        state = [(l ^ 1, 1/Q(X) if l % 2 else X, c) for l, X, c in state]


def check_H():
    V = realise(H, True)
    assert len(V) == 32
    chosen = {ray(*p) for p in [
        (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (1, 2, 1),
        (3, 1, 2), (3, 1, 5), (-1, 3, 2), (0, 1, 2), (-1, 0, 2), (1, 1, 2)]}

    def orth(p, q):
        return sum(a*b for a, b in zip(p, q)) == 0

    assert chosen <= V and not any(orth(p, q) for p, q in combinations(chosen, 2))
    bases = [b for b in combinations(V, 3) if all(orth(p, q) for p, q in combinations(b, 2))]
    assert len(bases) == 16 and all(len(chosen.intersection(b)) == 1 for b in bases)
    for state in rotations(H):
        assert realise(state, True) == V
        V = {ray(-y, x, z) for x, y, z in V}
    print('H has 32 rays, 16 bases and the displayed colouring')


def check_example(name, n, expected_bases, expected_four):
    src = Path(__file__).resolve().parents[2]/'experiments/local-minimality'/name
    field, *rows = src.read_text().splitlines()
    assert int(field) == 2
    V = [tuple(map(int, row.split())) for row in rows]
    assert len(V) == n and all(len(p) == 6 and any(p) for p in V)
    if name == 'ck31.txt':
        assert all(not any(p[1::2]) for p in V)
        assert {ray(*p[::2]) for p in V} == realise(CK, False)

    def mul(p, q):
        a, b = p
        c, d = q
        return a*c+2*b*d, a*d+b*c

    def dot(i, j):
        terms = [mul(V[i][k:k+2], V[j][k:k+2]) for k in (0, 2, 4)]
        return tuple(map(sum, zip(*terms)))

    N = [set() for _ in V]
    for i, j in combinations(range(n), 2):
        d = dot(i, j)
        assert mul(d, d) != mul(dot(i, i), dot(j, j))
        if d == (0, 0):
            N[i].add(j)
            N[j].add(i)
    bases = [{i, j, k} for i, j, k in combinations(range(n), 3)
             if j in N[i] and k in N[i] & N[j]]
    four = [i for i in range(n) if sum(not (b & N[i]) for b in bases) == 4]
    assert len(bases) == expected_bases and four == expected_four

    def colourable(left, forbidden):
        if not left:
            return True
        b = min(left, key=lambda e: len(e-forbidden))
        return any(colourable([e for e in left if i not in e], forbidden | N[i])
                   for i in b-forbidden)

    assert not colourable(bases, set())
    assert all(colourable([b for b in bases if i not in b], {i}) for i in range(n))
    print(name, 'critical for ray deletion, four untouched at', four)
    if name == 'ck31.txt':
        assert all(colourable([b for b in bases if b != removed], set()) for removed in bases)
        outside = [(i, j) for i in range(n) for j in N[i] if i < j and not N[i] & N[j]]
        assert len(outside) == 20
        plain = [p[::2] for p in V]
        touched = set()
        for i, j in outside:
            N[i].remove(j)
            N[j].remove(i)
            assert colourable(bases, set())
            N[i].add(j)
            N[j].add(i)
            # A new ray in a triple must be the common normal of its CK endpoints.
            a, b = plain[i], plain[j]
            p = ray(*(a[k-2]*b[k-1]-a[k-1]*b[k-2] for k in range(3)))
            if 0 in (a[2], b[2], p[2]):
                neighbors = {k for k, q in enumerate(plain) if sum(x*y for x, y in zip(p, q)) == 0}
                assert neighbors == {i, j}
                touched.add(p)
        assert touched == {(1, 2, 5), (1, 2, -5), (2, -1, 5), (2, -1, -5)}
        print('All CK triples and 20 outside edges essential, four possible new touched triples')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_H()
    check_example('ck31.txt', 31, 17, [0])
    check_example('peres33.txt', 33, 16, [0, 5, 24])
