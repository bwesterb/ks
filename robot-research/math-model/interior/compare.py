"""Exact homogeneous linear contradictions at the leaves of relations.cpp."""
from collections import Counter
from math import gcd
import sys


def equations(row):
    name, octants, graph, *equalities = row.split()
    c = list(map(int, octants))
    n = len(c)
    assert n == ord(name[0])-63 and len(equalities) == 3

    def pairs(bits):
        z = int(bits)
        for b in range(n):
            for a in range(b):
                if z & 1:
                    yield a, b
                z >>= 1
        assert z == 0

    def log_ratio(a, i):
        # The third cyclic log ratio is minus the sum of the first two.
        v = [0]*(2*n)
        v[2*a] = (i == 1) - (i == 3)
        v[2*a+1] = (i == 2) - (i == 3)
        return v

    eq, terms = [], []
    for i, bits in enumerate(equalities, 1):
        for a, b in pairs(bits):
            sign = 1 if (c[a] ^ c[b]) in (0, i) else -1
            eq.append(tuple(u-sign*v for u, v in zip(log_ratio(a, i), log_ratio(b, i))))
    for a, b in pairs(graph):
        i = c[a] ^ c[b]
        assert i in (1, 2, 3)
        for sign, j in [(1, i % 3 + 1), (-1, (i+1) % 3 + 1)]:
            terms.append(tuple(sign*(u+v) for u, v in zip(log_ratio(a, j), log_ratio(b, j))))
    return eq, terms


def reduce_equalities(eq, terms):
    for j in range(len(terms[0])):
        pivot = next((r for r in eq if r[j]), None)
        if pivot is None:
            continue
        if pivot[j] < 0:
            pivot = tuple(-x for x in pivot)

        def project(r):
            return tuple(pivot[j]*x-r[j]*y for x, y in zip(r, pivot))

        eq = [project(r) for r in eq]
        # All terms get the SAME positive scale so we can compare them.
        terms = [project(r) for r in terms]
    return terms


def normalized(v):
    d = gcd(*v)
    return v if d <= 1 else tuple(t//d for t in v)


def impossible(negative, weak=None):
    """Fourier-Motzkin elimination. True marks a strict inequality."""
    rows = {normalized(u): True for u in negative}
    if weak is not None:
        rows.setdefault(normalized(weak), False)
    while rows:
        if any(not any(r) and strict for r, strict in rows.items()):
            return True
        best = None
        for j in range(len(negative[0])):
            a = sum(r[j] > 0 for r in rows)
            b = sum(r[j] < 0 for r in rows)
            if a+b and (best is None or a*b < best):
                best, k = a*b, j
                if best == 0:
                    break
        if best is None:
            return False
        lo = [r for r in rows if r[k] < 0]
        hi = [r for r in rows if r[k] > 0]
        out = {r: q for r, q in rows.items() if not r[k]}
        for p in lo:
            for q in hi:
                z = normalized(tuple(q[k]*x-p[k]*y for x, y in zip(p, q)))
                out[z] = out.get(z, False) or rows[p] or rows[q]
        rows = out
    return False


def contradiction(row):
    terms = reduce_equalities(*equations(row))
    if impossible(terms):
        return "linear"
    for i, a in enumerate(terms):
        for j, b in enumerate(terms):
            if i//2 == j//2:
                continue
            diff = tuple(y-x for x, y in zip(a, b))
            if not impossible(terms, weak=diff):
                continue
            # b > a, so the partner of b must be less than the partner of a.
            partner = tuple(y-x for x, y in zip(terms[i ^ 1], terms[j ^ 1]))
            if impossible(terms+[partner]):
                return "comparison"
    raise AssertionError(row)


if __name__ == "__main__":
    counts = Counter(contradiction(row) for row in sys.stdin)
    print(dict(counts))
    assert counts["comparison"] > 0 and counts["linear"] > 0
