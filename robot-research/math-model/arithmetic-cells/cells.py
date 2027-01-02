"""Exact finite cells for 110 and its variants. Run with assertions enabled."""
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def primitive(x):
    d = gcd(*x)
    if next(a for a in x if a) < 0:
        d = -d
    return tuple(a // d for a in x)


def rotate(x, w):
    return primitive(tuple(2 * dot(x, w) * a - dot(w, w) * b
                           for a, b in zip(w, x)))


def bit(i):
    return 1 << i


def ids(m):
    while m:
        yield (m & -m).bit_length() - 1
        m &= m - 1


def mask(indices):
    return sum(bit(i) for i in indices)  # distinct indices


def subsets(m):
    x = m
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & m


G = {primitive(x) for x in product(range(-2, 3), repeat=3)
     if dot(x, x) in (1, 2, 3, 5, 6)}
assert len(G) == 37


def cut(w):
    H = G & {rotate(x, w) for x in G}
    J = {x for x in H if any(dot(x, y) == 0 for y in G - H)}
    return H, J


class Cell:
    def __init__(self, p):
        w = {3: (1, 1, 1), 5: (2, 1, 0)}[p]
        H, J = cut(w)
        cuts = {frozenset(cut(v)[0]) for v in G if dot(v, v) == p}
        assert len(cuts) == p + 1
        for L in cuts:
            if L != H:
                assert len(H & L) == (1 if p == 5 else 3)
        self.V = V = sorted(J) + sorted(H - J) + sorted(G - H)
        self.full = bit(len(V)) - 1
        self.h = bit(len(H)) - 1
        self.j = bit(len(J)) - 1
        self.k = self.h ^ self.j
        self.q = [V.index(rotate(x, w)) for x in sorted(J)]
        assert sorted(self.q) == list(range(len(J)))
        self.A = [mask(i for i, y in enumerate(V) if dot(x, y) == 0)
                  for x in V]
        assert all(not (self.A[i] & self.j) for i in ids(self.j))
        self.T = [mask(t) for t in combinations(range(len(V)), 3)
                  if all(self.A[i] & bit(l) for i, l in combinations(t, 2))]
        assert len(self.T) == 22
        self.on = [[t for t in self.T if t & bit(i)] for i in range(len(V))]

    def turn(self, P):
        return mask(self.q[i] for i in ids(P))

    def eligible(self, X, U):
        """Every member of X has degree >= 3 and a full basis in U."""
        for i in ids(X):
            if (self.A[i] & U).bit_count() < 3:
                return False
            if not any(t & U == t for t in self.on[i]):
                return False
        return True

    def inside(self, limit, Y=None, X=0):
        """Nonempty eligible interiors with the whole overlap available."""
        if Y is None:
            Y = self.full ^ self.h
        if X:
            if not self.eligible(X, X | Y | self.h):
                return
            if self.eligible(X, X | self.h):
                yield X
            if X.bit_count() >= limit:
                return
        while Y:
            a = Y & -Y
            Y ^= a
            yield from self.inside(limit, Y, X | a)

    def feasible(self, B, S=0, Z=0):
        """S is independent and Z includes every neighbour of S."""
        for t in B:
            if t & S:
                continue
            for i in ids(t & ~Z):
                if self.feasible(B, S | bit(i), Z | self.A[i]):
                    return True
            return False
        return True

    def relation(self, X, P):
        """Bit s records extendibility when precisely s in P get one."""
        assert P & ~self.j == 0 and not X & P
        B = [t for t in self.T if t & (X | P) == t]
        R = 0
        for s in subsets(P):
            Z = P ^ s
            for i in ids(s):
                Z |= self.A[i]
            if self.feasible(B, s, Z):
                R |= bit(s)
        return R

    def copies(self):
        path = Path(__file__).resolve().parents[2] / "experiments/local-minimality/ck31.txt"
        C = [tuple(map(int, row.split()[::2]))
             for row in path.read_text().splitlines()[1:]]
        return {mask(self.V.index(primitive(tuple(x[i] * s[i] for i in w)))
                     for x in C)
                for w in permutations(range(3))
                for s in product((-1, 1), repeat=3)}

    def single(self):
        """Independently classify uncolourable subsets of G through 31."""
        copies = self.copies()
        assert len(copies) == 6
        for c in copies:
            B = [t for t in self.T if t & c == t]
            assert c.bit_count() == 31 and len(B) == 17
            assert not self.feasible(B)
            assert all(self.feasible([t for t in B if t != s]) for s in B)
        found = set()
        calls = 0

        def visit(U, required):
            nonlocal calls
            calls += 1
            B = [t for t in self.T if t & U == t]
            if self.feasible(B):
                return
            for t in B.copy():
                if not self.feasible([s for s in B if s != t]):
                    B.remove(t)
            core = 0
            for t in B:
                core |= t
            if (core | required).bit_count() <= 31:
                assert core in copies
                found.add(core)
            for i in ids(core & ~required):
                visit(U ^ bit(i), required)
                required |= bit(i)

        visit(self.full, 0)
        assert found == copies
        print("single cell", calls, "calls,", len(found), "copies")
