"""081g. Exact checks for the coordinate-plane reduction."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "arithmetic-cells"))
from cells import G, Cell, bit, dot, ids, mask, primitive


def orbit(x):
    return {primitive(tuple(x[i] * s[i] for i in p))
            for p in permutations(range(3))
            for s in product((-1, 1), repeat=3)}


def finite_family():
    extra = ((0, 1, 7), (1, 5, 7), (1, 7, 10), (0, 1, 10), (0, 7, 10))
    V = sorted(G.union(*(orbit(x) for x in extra)))
    A = [{j for j, y in enumerate(V) if not dot(x, y)} for x in V]
    T = sorted((i, j, k) for i in range(len(V)) for j in A[i] if i < j
               for k in A[i] & A[j] if j < k)
    print("rays pairs bases", len(V), sum(map(len, A)) // 2, len(T))
    assert len(V) == 121 and len(T) == 64
    p = (3, 1, 1)
    for t in T:
        if all(dot(V[i], V[i]) != 5 for i in t):
            assert any(2 * dot(p, V[i])**2 > dot(p, p) * dot(V[i], V[i]) for i in t)
    return V, T


def clauses(V, T):
    contains = [mask(k for k, t in enumerate(T) if i in t) for i in range(len(V))]
    norm = [dot(x, x) for x in V]
    D = set()
    for p in product(range(-10, 11), repeat=3):
        if p <= (0, 0, 0) or p != primitive(p):
            continue
        a, d = bit(len(T)) - 1, dot(p, p)
        for x, q, t in zip(V, norm, contains):
            if 2 * dot(x, p)**2 > d*q:
                a &= ~t
        D.add(a)
    out = []
    for c in sorted(D, key=lambda x: (x.bit_count(), x)):
        if not any(k & c == k for k in out):
            out.append(c)
    print("clauses, minimal", len(D), len(out))
    return out


def cap_search(V, T, clauses):
    B = list(map(mask, T))
    inside = mask(i for i, x in enumerate(V) if x in G)
    calls = 0
    hits = set()

    def visit(U, banned, todo):
        nonlocal calls
        calls += 1
        if not todo:
            assert not U & ~inside
            hits.add(U)
            return
        if U.bit_count() >= 33:
            return
        first = min((c & ~banned for c in todo), key=int.bit_count)
        for j in ids(first):
            X = U | B[j]
            if X.bit_count() <= 33:
                present = mask(i for i, t in enumerate(B) if t & X == t)
                if not banned & present:
                    visit(X, banned, [c for c in todo if not c & present])
            banned |= bit(j)

    visit(0, 0, clauses)
    print("calls, leaves by size", calls, sorted(Counter(x.bit_count() for x in hits).items()))
    return hits


def minimal_sets():
    g = Cell(3)
    found = set()

    def fails(U):
        return not g.feasible([t for t in g.T if t & U == t])

    def visit(U, required):
        if not fails(U):
            return
        Z = U
        for i in ids(U):
            if fails(Z ^ bit(i)):
                Z ^= bit(i)
        found.add(Z)
        for i in ids(Z & ~required):
            visit(U ^ bit(i), required)
            required |= bit(i)

    visit(g.full, 0)
    print("critical sets in G", Counter(x.bit_count() for x in found))
    assert {x for x in found if x.bit_count() == 31} == g.copies()
    critical = {frozenset(g.V[i] for i in ids(x)) for x in found}
    while found:
        t = min(found, key=lambda x: (x.bit_count(), x))
        missing = [g.V[j] for j in ids(g.full ^ t)]
        copies = {g.full ^ mask(g.V.index(primitive(tuple(x[i]*s[i] for i in p)))
                                for x in missing)
                  for p in permutations(range(3))
                  for s in product((-1, 1), repeat=3)}
        print("order, copies, bases, omitted", t.bit_count(), len(copies),
              sum(t & s == s for s in g.T), missing)
        assert copies <= found
        found -= copies
    return critical


if __name__ == "__main__":
    V, T = finite_family()
    critical = minimal_sets()
    for h in cap_search(V, T, clauses(V, T)):
        assert any(c <= {V[i] for i in ids(h)} for c in critical)
