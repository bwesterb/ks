"""Sharp cap heights, the two patterns handled by turning angles in 088k."""
from itertools import combinations
from math import isqrt
from pathlib import Path

from six_extreme import (S, Interval, interval, Dual, enclose, dot, cross,
                         positive_definite, PAIRS)

assert __debug__
HERE = Path(__file__).resolve().parent


def root(x):
    if isinstance(x, Dual):
        z = root(x.x)
        return Dual(z, x.dx/(2*z))
    assert x.l > 0
    return Interval(isqrt(x.l*S), isqrt(x.h*S)+1)


def series(z, sign):
    # atan (sign=-1) or atanh (sign=1)
    assert 3*max(abs(z.l), abs(z.h)) <= 2*S
    w = sign*z*z
    total = 0
    for i in reversed(range(180)):
        total = interval(1)/(2*i+1)+w*total
    # (2/3)^361 / (1-(2/3)^2)
    assert 9*(2**361)*10**60 < 5*(3**361)
    return z*total+Interval(-S//10**60, S//10**60)


PI = 16*series(interval(1)/5, -1)-4*series(interval(1)/239, -1)


def angle(x, y):
    if isinstance(x, Dual):
        t = root(x.x*y.x/(1-x.x-y.x))
        return Dual(angle(x.x, y.x), -t*(x.dx/(2*x.x*(1-x.x))+y.dx/(2*y.x*(1-y.x))))
    half = root(1-x-y)/(root((1-x)*(1-y))+root(x*y))
    return 2*series(half, -1)


def path_edges(path):
    return [tuple(sorted((u, v))) for u, v in zip(path, path[1:])]


def paths(j):
    if j == 48:
        return (2, 0, 1, 8), (2, 5, 4, 1), (0, 6, 7, 10, 11, 8), (2, 3, 9, 8)
    assert j == 63
    return (5, 2, 0, 6), (5, 4, 1, 0), (2, 3, 8, 9, 7, 6), (5, 10, 11, 6)


def flows(j, A, B):
    spine, P, Q, R = map(path_edges, paths(j))
    weights = dict(zip(spine, (A-1, A+B-1, B-1)))
    for edges, w in [(P, A), (Q, B), (R, A*0+1)]:
        weights.update(dict.fromkeys(edges, w))
    return weights


def turns(j, point):
    D, A, B = point[:3]
    H = [y for x in point[3:] for y in (x, 1-D-x)]
    weights = flows(j, A, B)
    deriv = [0]*12
    angles = {}
    for (i, k), w in weights.items():
        cot = root(H[i]*H[k]/(1-H[i]-H[k]))
        deriv[i] += w*cot
        deriv[k] += w*cot
        angles[i, k] = angle(H[i], H[k])
    lam = [a/(2*x*(1-x)) for a, x in zip(deriv, H)]
    spine, P, Q, R = map(path_edges, paths(j))
    a, b, c = [angles[k] for k in spine]
    p, q, r = [sum(angles[k] for k in e) for e in (P, Q, R)]
    residual = [a+b+p-PI, b+c+q-PI, r-a-b-c]
    residual.extend(lam[i]-lam[i+1] for i in range(0, 12, 2))
    return residual, H, deriv, lam


def isolate(j):
    path = HERE / 'turn_parameters.txt'
    row = path.read_text().splitlines()[int(j == 63)]
    center = [interval(int(t))/10**45 for t in row.split()]
    radius = S//10**28
    box = [x+Interval(-radius, radius) for x in center]
    f = turns(j, center)[0]
    cols = []
    for k in range(9):
        u = [Dual(x, int(i == k)) for i, x in enumerate(box)]
        cols.append([y.dx for y in turns(j, u)[0]])
    steps = enclose(list(zip(*cols)), f)
    assert all(-radius < x.l <= x.h < radius for x in steps)
    D, A, B = box[:3]
    assert (A-1).l > 0 and (B-1).l > 0
    assert (10**5*D-7247).excludes_zero() and ((10**5*D-7247).l > 0) == (j == 63)
    assert (10**4*D-726).h < 0
    print(j, 'D in', D.l, D.h, 'times 10^-65')
    return box


def q(x):
    return series(1-2*x, 1)


def max_two(a, b):
    return Interval(max(a.l, b.l), max(a.h, b.h))


def outside(j, box, bounds):
    """Prove the global upper support inequality."""
    lo, hi, sums, contacts = bounds
    D, A, B = box[:3]
    _, H, deriv, lam = turns(j, box)
    a, b = [], []
    M = [[interval(0) for _ in H] for _ in H]

    def square(i, k, w, x, y):
        M[i][i] += w*x*x
        M[k][k] += w*y*y
        M[i][k] += w*x*y
        M[k][i] += w*x*y

    for i, (l, h, r) in enumerate(zip(lo, H, hi)):
        assert 0 < l.l <= l.h < h.l <= h.h < r.l <= r.h < S
        left = (q(l)-q(h))/(h-l)
        right = (q(h)-q(r))/(r-h)
        U = max_two(left, right)
        a.append((U+2)/2)
        b.append((U-2)/2)
        # q'' decreases, so the largest quadratic remainder occurs at l.
        remainder = (left-interval(1)/(2*h*(1-h)))/(h-l)
        M[i][i] -= deriv[i]*remainder

    for k, (i, r) in enumerate(PAIRS):
        assert (sums[k]-1+D).l > 0 and lam[i].l > 0
        square(i, r, lam[i]/(sums[k]-1+D), 1, 1)

    weights = flows(j, A, B)
    assert set(weights) == set(PAIRS) | set(contacts)
    eta = interval(1)/(20 if j == 48 else 10)
    for (i, k), s in contacts.items():
        s = max_two(s, lo[i]+lo[k])
        assert (1-s).l > 0
        f, g = (lo[i], s-lo[i]), (s-lo[k], lo[k])
        # The maximum is at an endpoint, including possible ties.
        top = max_two(q(f[0])+q(f[1]), q(g[0])+q(g[1]))
        best = max_two(angle(*f), angle(*g))
        gap = top-q(H[i])-q(H[k])
        assert gap.l > 0
        t = root(H[i]*H[k]/(1-H[i]-H[k]))
        coeff = weights[i, k]*(angle(H[i], H[k])+t*gap-best)/(gap*gap)
        assert coeff.l > 0
        square(i, k, coeff*(1-eta), a[i], a[k])
        for r in i, k:
            M[r][r] -= 2*coeff*(interval(1)/eta-1)*b[r]*b[r]

    # Outward rounding to a lower bound in the semidefinite order.
    result = []
    for i, row in enumerate(M):
        v = [x.l for x in row]
        v[i] -= sum(x.h-x.l for x in row)
        result.append(v)
    assert all(list(a) == b for a, b in zip(zip(*result), result))
    positive_definite(result)


def example(box):
    """Propagate the optimal heights along a spanning tree."""
    j = 48
    _, H, _, _ = turns(j, box)
    spine, P, Q, R = paths(j)
    basis = {spine[0]: (interval(1), interval(0))}
    for path, sign in [(spine, 1), (P, -1), (Q, -1), (R, 1)]:
        for i, k in zip(path, path[1:]):
            x, y = basis[i]
            if k in basis:
                continue
            r = root((1-H[i])*(1-H[k]))
            c = -root(H[i]*H[k])/r
            s = -sign*root(1-H[i]-H[k])/r
            basis[k] = (x*c-y*s, x*s+y*c)
    z = [tuple(root(1-h)*t for t in basis[i])+(root(h),) for i, h in enumerate(H)]
    z.extend(cross(z[i], z[k]) for i, k in PAIRS)
    E = set(flows(j, *box[1:3]))
    for k, (i, r) in enumerate(PAIRS):
        E.update([(i, 12+k), (r, 12+k)])
    for i, r in combinations(range(18), 2):
        assert any(x.excludes_zero() for x in cross(z[i], z[r]))
        assert dot(z[i], z[r]).excludes_zero() == ((i, r) not in E)
    assert [t for t in combinations(range(18), 3) if set(combinations(t, 2)) <= E] == [
        (*pair, 12+k) for k, pair in enumerate(PAIRS)]
