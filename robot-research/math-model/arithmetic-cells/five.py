"""Reproduce the five-adic checks in 110. Python 3, assertions enabled."""
from collections import Counter
from cells import Cell, bit, ids, mask, subsets


def profiles(g):
    L = {P: {} for P in subsets(g.j)}
    counts = Counter()
    for X in g.inside(15):
        n = X.bit_count()
        counts[n] += 1
        for P in L:
            if g.eligible(X, X | P):
                R = g.relation(X, P)
                L[P][R] = min(n, L[P].get(R, 16))
    print("interiors", sorted(counts.items()))
    print("relations", sum(map(len, L.values())))
    return L


def residual(g, L):
    # Return relations in leaf coordinates. Test replacement in parent coordinates.
    for P in L:
        T = g.turn(P)
        for R, n in L[P].items():
            S = mask(g.turn(s) for s in ids(R))
            if S == mask(subsets(T)):
                continue
            if any(B & S == B and m <= n for B, m in L[T].items()):
                continue
            yield P, n, R


def split(g):
    """No partition of the outside of a CK copy can survive a reversal."""
    sizes = Counter()
    for c in g.copies():
        U = c & ~g.h
        parts = []
        while U:
            X = U & -U
            while True:
                old = X
                for t in g.T:
                    if t & X and t & c == t:
                        X |= t & ~g.h
                if X == old:
                    break
            U ^= X
            parts.append(X.bit_count())
        sizes[tuple(sorted(parts))] += 1
    print("outside components", sorted(sizes.items()))
    assert sizes == {(2, 23): 4, (24,): 1, (2, 28): 1}


def run():
    g = Cell(5)
    assert (g.j, g.h) == (31, 127)
    assert g.q == [0, 1, 2, 4, 3]
    assert all((g.A[i] & g.h).bit_count() <= 1 for i in ids(g.full ^ g.h))
    g.single()
    split(g)
    L = profiles(g)
    F = list(residual(g, L))
    print("left", len(F), sorted(Counter((n, P.bit_count()) for P, n, R in F).items()))
    for P, n, R in F:
        assert n + P.bit_count() >= 16
        if n + P.bit_count() == 16:
            assert R & bit(0)
    pairs = Counter()
    for P, n, R in F:
        for Q, m, S in F:
            if Q != g.turn(P):
                continue
            T = mask(g.turn(s) for s in ids(S))
            for D in subsets(g.k):
                N = n + m + (P | D).bit_count()
                if N <= 31:
                    pairs[N] += 1
                    assert R & T & g.relation(D, P)
    print("two cells", sorted(pairs.items()))


if __name__ == "__main__":
    run()
