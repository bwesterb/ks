"""Exact old supports and all outside graphs for the extension test in 056ao4."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, lcm
from pathlib import Path
import subprocess
import tempfile


# Arithmetic in Z[v] modulo one of the irreducible quintics in 056ao2.
R = (-79, -39, 62, 62, 9, 1)
S = (-23, -3, 10, 26, 5, 1)
z = (0, 0, 0, 0, 0)
u = (1, 0, 0, 0, 0)
v = (0, 1, 0, 0, 0)


def add(a, b):
    return tuple(i+j for i, j in zip(a, b))


def sub(a, b):
    return tuple(i-j for i, j in zip(a, b))


def scale(a, k):
    return tuple(i*k for i in a)


def mul(a, b):
    t = [0]*9
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                t[i+j] += x*y
    for i in range(8, 4, -1):
        for j in range(5):
            t[i+j-5] -= t[i]*poly[j]
    return tuple(t[:5])


def prod(*a):
    p = u
    for b in a:
        p = mul(p, b)
    return p


def convolution(a, b):
    c = [z]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = add(c[i+j], mul(x, y))
    return c


def metric():
    h, j = add(u, v), sub(u, v)
    h2 = mul(h, h)
    h4 = mul(h2, h2)
    v2 = mul(v, v)
    v4 = mul(v2, v2)
    # P = (1+T) h^4 (j+T)^4 + 4v h² (j+T)² (2v²T−(h+T)²) + 16v⁴T(h²+T).
    k2 = convolution((j, u), (j, u))
    t = convolution(convolution(k2, k2), (h4, h4))
    a = convolution(k2, (scale(h2, -1), scale(sub(v2, h), 2), scale(u, -1)))
    for i, c in enumerate(a):
        t[i] = add(t[i], scale(prod(v, h2, c), 4))
    t[1] = add(t[1], scale(mul(v4, h2), 16))
    t[2] = add(t[2], scale(v4, 16))
    Q = (h4, sub(scale(mul(h2, j), 2), scale(v, 4)), sub(mul(j, j), scale(v, 4)))
    # Eliminate T² and higher powers by the quadratic Q.
    while len(t) > 2:
        c = t[-1]
        t = [mul(q, Q[2]) for q in t]
        for i in range(3):
            t[i-3] = sub(t[i-3], mul(c, Q[i]))
        assert t.pop() == z
    c, d = t
    g = gcd(*c, *d)
    d = tuple(w//g for w in d)
    c = tuple(-w//g for w in c)
    assert d != z and add(add(prod(Q[0], d, d), prod(Q[1], d, c)), prod(Q[2], c, c)) == z
    return d, mul(v, d), c


def dot(a, b):
    return add(add(mul(a[0], b[0]), mul(a[1], b[1])), mul(a[2], b[2]))


def prim(a):
    g = gcd(*(i for c in a for i in c))
    assert g > 0
    return tuple(tuple(i//g for i in c) for c in a)


def dual(a):
    return prim(tuple(mul(c, d) for c, d in zip(a, G)))


def inverse_multiple(c):
    # Return h with c*h a nonzero scalar. Solve for the kernel
    # of the last four rows of the matrix of multiplication by c.
    powers = [mul(c, tuple(int(i == j) for i in range(5))) for j in range(5)]
    rows = [list(r) for r in list(zip(*powers))[1:]]
    p, cols = 0, []
    for j in range(5):
        h = next((k for k in range(p, 4) if rows[k][j]), None)
        if h is None:
            continue
        rows[p], rows[h] = rows[h], rows[p]
        cols.append(j)
        for k, r in enumerate(rows):
            if k != p and r[j]:
                a = [rows[p][j]*x-r[j]*b for x, b in zip(r, rows[p])]
                g = gcd(*a)
                rows[k] = [x//g for x in a]
        p += 1
    assert len(cols) == 4
    b = next(i for i in range(5) if i not in cols)
    m = lcm(*(r[j] for r, j in zip(rows, cols)))
    h = [m]*5
    for r, j in zip(rows, cols):
        h[j] = -r[b]*m//r[j]
    h = tuple(h)
    assert mul(c, h) != z and mul(c, h)[1:] == (0,)*4
    return h


def norm(a):
    h = inverse_multiple(next(c for c in a if c != z))
    r = prim(tuple(mul(c, h) for c in a))
    if next(j for c in r for j in c if j) < 0:
        r = tuple(scale(c, -1) for c in r)
    return r


def perp(a, b):
    a, b = dual(a), dual(b)
    return norm(tuple(sub(mul(a[i-2], b[i-1]), mul(a[i-1], b[i-2])) for i in range(3)))


def old():
    X = (z, z, u)
    E, F = (u, u, u), (u, scale(u, -1), u)

    def bar(a):
        return perp(a, perp(X, a))

    A, B, C = perp(bar(E), F), perp(bar(E), bar(F)), perp(E, bar(F))
    D = perp(E, F)
    f, g = perp(bar(A), bar(B)), perp(bar(C), bar(B))
    p = bar(D)
    m0, m1 = perp(p, bar(A)), perp(p, bar(C))
    f1, g1 = perp(f, p), perp(g, p)
    f2, g2 = perp(f, f1), perp(g, g1)
    assert dot(f2, dual(g2)) == z and dot(m0, dual(m1)) == z
    return [f, f1, f2, m0, m1, p, g, g1, g2, A, B, C, D, E, F,
            bar(A), bar(B), bar(C), bar(E), bar(F), perp(X, A),
            perp(X, B), perp(X, C), perp(X, E), perp(X, F), X]


def bitmask(s):
    return sum(1 << j for j in s)


def colours(g):
    frames = [bitmask([i, j, k]) for i, j, k in combinations(range(26), 3)
              if g[i] >> j & 1 and g[i] >> k & 1 and g[j] >> k & 1]
    assert len(frames) == 9

    def search(on, off):
        b = next((t for t in frames if not t & on), None)
        if b is None:
            yield on
            return
        for i in range(26):
            if (b & ~off) >> i & 1:
                yield from search(on | 1 << i, off | g[i])

    return list(search(0, 0))


def graphs(n):
    """Enumerate outside graphs, mixed edges and support counts modulo permutations."""
    pairs = list(combinations(range(n), 2))

    def matrix(links):
        M = [0]*n
        for i, j in links:
            M[i] |= 1 << j
            M[j] |= 1 << i
        return tuple(M)

    def orbit(g, p):
        return tuple(bitmask(j for j in range(n) if g[p[i]] >> p[j] & 1)
                     for i in range(n))

    images = list(permutations(range(n)))
    for k in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if k >> i & 1]
        g = matrix(edges)
        if any((g[i] & g[j]).bit_count() > 1 for i, j in pairs):
            continue
        if any(orbit(g, p) < g for p in images):
            continue
        syms = [p for p in images if orbit(g, p) == g]
        pure = bitmask(i for i in range(n)
                       if any(g[i] & g[j] for j in range(n) if g[i] >> j & 1))
        eligible = [(i, j) for i, j in edges if not g[i] & g[j]]
        for k in range(1 << len(eligible)):
            h = matrix([e for j, e in enumerate(eligible) if k >> j & 1])
            if any(orbit(h, p) < h for p in syms):
                continue
            u = [p for p in syms if orbit(h, p) == h]
            A = bitmask(i for i in range(n) if not h[i] and not (pure >> i & 1))
            for t in product(range(3), repeat=n):
                if any(t[i] < 2 and (t[i]+g[i].bit_count() < 3 or A >> i & 1
                                     or t[i] < h[i].bit_count()) for i in range(n)):
                    continue
                if any(t[i] == t[j] == 2 and ((A >> i & 1 and A >> j & 1)
                                              or h[i] >> j & 1) for i, j in edges):
                    continue
                if any(tuple(t[i] for i in p) < t for p in u):
                    continue
                yield g, h, A, t


def data():
    Q = old()
    assert len(set(Q)) == 26 and all(norm(a) == a for a in Q)
    D = sorted({perp(Q[i], Q[j]) for i, j in combinations(range(26), 2)}-set(Q))
    assert len(D) == 168
    N = [dual(q) for q in Q]
    g = [bitmask(j for j, r in enumerate(Q) if dot(h, r) == z) for h in N]
    assert sum(m.bit_count() for m in g) == 98
    B = colours(g)
    assert len(set(B)) == len(B) == 631
    s, a = [], []
    for d in D:
        t = [j for j, r in enumerate(N) if dot(d, r) == z]
        pair = [(k, j) for k, j in combinations(t, 2) if g[k] >> j & 1]
        assert len(pair) <= 1
        s.append(bitmask(t))
        a.append(bitmask(pair[0]) if pair else 0)
    assert Counter((m.bit_count(), bool(k)) for m, k in zip(s, a)) == {
        (2, False): 140, (2, True): 21, (3, False): 6, (3, True): 1}
    edges = [(i, j) for i, h in enumerate(map(dual, D))
             for j in range(i) if dot(h, D[j]) == z]
    assert len(edges) == (10 if poly == R else 2)
    for i, j in edges:
        assert not s[i] & s[j] and not (a[i] and a[j])
    lines = [g, B, [len(D), len(edges)]]
    lines.extend(zip(s, a))
    lines.extend(edges)
    for n in range(1, 6):
        lines.extend((n, *h, *m, A, *t) for h, m, A, t in graphs(n))
    lines.append((0,))
    return ''.join(' '.join(map(str, row))+'\n' for row in lines)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'search'
        subprocess.run(['g++', '-std=c++20', '-O3', '-march=native',
                        '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=all',
                        Path(__file__).with_suffix('.cpp'), '-o', exe], check=True)
        for poly in [R, S]:
            G = metric()
            print('R' if poly == R else 'S', flush=True)
            subprocess.run([exe], input=data().encode(), check=True)
