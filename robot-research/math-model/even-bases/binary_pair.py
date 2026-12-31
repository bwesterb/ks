"""057zzay. Exclude every graph from binary_pair.cpp by exact arithmetic."""
from collections import Counter
from itertools import combinations
import sys


def graph(line):
    n = ord(line[0])-63
    assert len(line) == 1+(n*(n-1)+11)//12
    bits = ((ord(x)-63) >> k & 1 for x in line[1:] for k in reversed(range(6)))
    g = [set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if next(bits):
                g[i].add(j)
                g[j].add(i)
    bases = [(i, j, k) for i in range(n) for j in sorted(g[i]) if j > i
             for k in sorted(g[i] & g[j]) if k > j]
    return g, bases


def signs(g, bases):
    # The low bit is the affine constant. Higher bits are signs
    # of determinants in the smaller-label-first orientation.
    W = {}
    D = {}
    pivot = {}

    def reduce(x):
        while x > 1 and x.bit_length() in pivot:
            x ^= pivot[x.bit_length()]
        return x

    def add(x):
        x = reduce(x)
        if x > 1:
            pivot[x.bit_length()] = x
        return x != 1

    for u in g:
        for i, j in combinations(sorted(u), 2):
            assert (i, j) not in W
            W[i, j] = 1 << (len(W)//2+1)
            W[j, i] = W[i, j] ^ 1
    for x, u in enumerate(g):
        for y in u:
            for i in u-{y}:
                for j in g[y]-{x}:
                    assert j not in g[i]
                    d = W[i, y] ^ W[x, j]
                    if i == j:
                        if not add(d):
                            return 'paths'
                    elif not add(d ^ D.setdefault((i, j), d)):
                        return 'paths'
                    else:
                        D[j, i] = D[i, j]

    # Sum zero requires opposite signs among known nonzero terms.
    rules = []
    for B in bases:
        for i, j in combinations(sorted(set(range(len(g)))-set(B)), 2):
            terms = []
            if j not in g[i]:
                if (i, j) not in D:
                    continue
                terms.append(D[i, j] ^ 1)
            for x in B:
                if x in g[i] or x in g[j]:
                    continue
                if (i, x) not in D or (j, x) not in D:
                    break
                terms.append(D[i, x] ^ D[j, x])
            else:
                if terms:
                    rules.append([t ^ terms[0] for t in terms[1:]])
    while True:
        before = len(pivot)
        for rule in rules:
            left = {reduce(x) for x in rule}-{0}
            if not left:
                return 'basis signs'
            if len(left) == 1 and not add(left.pop() ^ 1):
                return 'basis signs'
        if len(pivot) == before:
            return None


# A polynomial in a,b is a dictionary from exponent pairs to coefficients.
def product(p, q):
    out = Counter()
    for (i, j), x in p.items():
        for (k, l), y in q.items():
            out[i+k, j+l] += x*y
    return out


def cross(u, v):
    out = []
    for i in range(3):
        t = product(u[i-2], v[i-1])
        t.subtract(product(u[i-1], v[i-2]))
        out.append({e: z for e, z in t.items() if z})
    return out


def nonzero_dot(u, v):
    t = Counter()
    for p, q in zip(u, v):
        t.update(product(p, q))
    return len({(i % 2, j % 2, z > 0) for (i, j), z in t.items() if z}) == 1


def contradiction(g, x, y, z, p, q):
    one, a, b = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}
    vectors = {x: (one, {}, {}), y: ({}, one, {}), z: ({}, {}, one),
               p: (one, {}, a), q: (one, b, {})}
    bound = {x: 0, y: 0, z: 0, p: 1, q: 1}
    assert len(vectors) == 5
    if q in g[p]:
        return True
    while True:
        best = 26
        for i in range(len(g)):
            if i in vectors:
                continue
            earlier = sorted((bound[j], j) for j in g[i] if j in vectors)
            if len(earlier) < 2:
                continue
            (c, u), (d, v) = earlier[:2]
            if c+d < best:
                best = c+d
                target = i, u, v
        if best == 26:
            return False
        i, u, v = target
        w = cross(vectors[u], vectors[v])
        if not any(w):
            return True
        if any(nonzero_dot(w, vectors[j]) for j in g[i]-{u, v} if j in vectors):
            return True
        vectors[i], bound[i] = w, best


def check(g, bases):
    reason = signs(g, bases)
    if reason:
        return reason
    for B in bases:
        for x in B:
            y, z = sorted(set(B)-{x})
            for p in sorted(g[y]-set(B)):
                for q in sorted(g[z]-set(B)):
                    if contradiction(g, x, y, z, p, q):
                        return 'polynomial'
    raise AssertionError('unresolved graph')


if __name__ == '__main__':
    assert __debug__
    counts = Counter(check(*graph(line.strip())) for line in sys.stdin)
    print(sum(counts.values()), counts)
