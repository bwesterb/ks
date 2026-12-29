""" Finds directions for embeddable graphs and proves that they exist.

Python 3 with numpy and scipy.

    python3 embeddings.py < graphs.g6 > found.txt

For every graph (graph6, one per line) it looks numerically for unit vectors
that are orthogonal along every edge and pairwise not parallel, and rounds
them.  Then prove() shows, with exact fractions, that an exact solution lies
close to the rounded one.  Output: graph6, the number of decimals and the
rounded coordinates as whole numbers; or graph6 and NONE.
"""

import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import least_squares


def decode(graph6):
    n = ord(graph6[0]) - 63
    bits = [(ord(c) - 63) >> (5 - i) & 1 for c in graph6[1:] for i in range(6)]
    pairs = [(x, y) for y in range(n) for x in range(y)]
    return n, [p for p, b in zip(pairs, bits) if b], \
        [p for p, b in zip(pairs, bits) if not b]


def jacobian(n, edges, V):
    J = np.zeros((len(edges) + n, 3 * n))
    for i, (a, b) in enumerate(edges):
        J[i, 3*a:3*a+3] = V[b]
        J[i, 3*b:3*b+3] = V[a]
    for v in range(n):
        J[len(edges) + v, 3*v:3*v+3] = 2 * V[v]
    return J


def prove(n, edges, others, W, scale):
    """ W: whole numbers; is there an exact solution close to W / scale?

    F(x) = (inner products along the edges, squared lengths - 1), J = F'(x0).
    Take any matrix A and look for a zero of G(y) = F(x0 + A y).  As F is
    quadratic, G(y) = F(x0) + J A y + Q(A y), where every entry of Q(z) is an
    inner product of two of the vectors in z, so at most 3 |z|^2 (all norms
    are maximum norms).  With f = |F(x0)|, d = |1 - J A| and a = |A|, the map
    y -> y - G(y) sends the ball of radius r into itself if
    f + d r + 3 a^2 r^2 <= r, and contracts it if d + 6 a^2 r < 1.  Then its
    fixed point is a solution, at most e = a r from x0 in every coordinate.
    A cross product changes by at most 2 e (|u| + |v| + e) <= 4 e (1 + e)
    + a little for rounding in each coordinate; 5 e is used, with e < 1/100.
    """
    V = W / scale
    J = jacobian(n, edges, V)
    if np.linalg.matrix_rank(J, tol=1e-7) < len(J):
        return False
    A = np.rint(np.linalg.pinv(J) * 2**20).astype(np.int64).astype(object)
    X = W.astype(object)
    Jx = np.zeros(J.shape, dtype=object)             # J times scale
    for i, (u, v) in enumerate(edges):
        Jx[i, 3*u:3*u+3] = X[v]
        Jx[i, 3*v:3*v+3] = X[u]
    for v in range(n):
        Jx[len(edges) + v, 3*v:3*v+3] = 2 * X[v]
    unit = scale * 2**20
    D = np.identity(len(J), dtype=object) * unit - Jx.dot(A)
    d = Fraction(max(sum(abs(int(x)) for x in row) for row in D), unit)
    a = Fraction(max(sum(abs(int(x)) for x in row) for row in A), 2**20)
    f = Fraction(max([abs(int(X[u].dot(X[v]))) for u, v in edges]
                     + [abs(int(x.dot(x)) - scale**2) for x in X]), scale**2)
    r = 2 * f + Fraction(1, 10**12)
    e = a * r
    if f + d*r + 3*a*a*r*r > r or d + 6*a*a*r >= 1 or e >= Fraction(1, 100):
        return False
    return all(Fraction(max(abs(int(c)) for c in np.cross(X[u], X[v])),
                        scale**2) > 5 * e for u, v in others)


def find(n, edges, others, rng, tries):
    """ The best solution of several: no two directions close together. """
    U, V = np.array(edges).T
    P, Q = np.array(others).T
    tri = [(a, b, c) for a, b in edges for c in range(b + 1, n)
           if (a, c) in edges and (b, c) in edges]
    best, least = None, 1e-2
    for t in range(tries):
        x = rng.normal(size=(n, 3))
        x /= np.linalg.norm(x, axis=1)[:, None]

        def F(x):
            x = x.reshape(n, 3)
            return np.r_[(x[U] * x[V]).sum(1), (x * x).sum(1) - 1]
        if t % 2:                       # first push the directions apart
            def H(x):
                y = x.reshape(n, 3)
                c = (y[P] * y[Q]).sum(1)
                return np.r_[F(x), .3 * np.maximum(0, np.abs(c) - .93)]
            x = least_squares(H, x.ravel(), max_nfev=60).x
        s = least_squares(F, np.ravel(x), xtol=1e-15, ftol=1e-15, gtol=1e-15,
                          jac=lambda x: jacobian(n, edges, x.reshape(n, 3)),
                          max_nfev=200)
        if s.cost > 1e-24:
            continue
        x = s.x.reshape(n, 3)
        m = np.linalg.norm(np.cross(x[P], x[Q]), axis=1).min()
        if m > least:
            least, best = m, x
            if m > .25:
                break
    if best is None:
        return None
    # turn it so that a triangle, or else an edge, lies along the axes
    a, b = tri[0][:2] if tri else edges[0]
    return best @ np.array([best[a], best[b], np.cross(best[a], best[b])]).T


def main():
    for graph6 in sys.stdin.read().split():
        n, edges, others = decode(graph6)
        rng = np.random.default_rng(1)
        for tries in (12, 60, 200):
            V = find(n, edges, others, rng, tries)
            for digits in (3, 4, 5, 6, 8) if V is not None else ():
                W = np.rint(V * 10**digits).astype(np.int64)
                if prove(n, edges, others, W, 10**digits):
                    print(graph6, digits, *W.ravel(), flush=True)
                    break
            else:
                continue
            break
        else:
            print(graph6, 'NONE', 'numerical' if V is not None else '',
                  flush=True)


if __name__ == '__main__':
    main()
