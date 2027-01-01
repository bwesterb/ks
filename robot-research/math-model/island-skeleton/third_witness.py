"""Finite scalar check for 064zk section 8, using rational endpoints."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt

SCALE = 2 ** 32


def root(z):
    """Enclose the square root between two dyadic rationals."""
    assert z >= 0
    n = isqrt(z.numerator * SCALE ** 2 // z.denominator)
    return F(n, SCALE), F(n + 1, SCALE)


def certify(K, k, B, b, V, v):
    # Intervals [K,k], [B,b], [V,v] for c^2, b^2 and d/c.
    H, h = 1 + B, 1 + b
    J, j = 1 + K, 1 + k
    l, L = 1 - v, 1 - V
    if b * k < 4:
        return 'frame'
    w, W = B / k, b / K        # lambda
    u, U = B * j / k, b * J / K  # capital Lambda
    # lambda <= V(1-j0 V), j0 = B0/(1+B0) >= B/H.
    # Maximize the concave upper bound on this interval of V.
    peak = max(V, min(v, H / (2 * B)))
    if w > peak * (1 - peak * B / H):
        return 'BD'
    g, G = 1 + K * V, 1 + k * v  # h of the note
    # Bound r by (7). Replacing h by G, L by l, K by its lower
    # bound, Lambda by its upper, gives a necessary quadratic.
    c = l * K * (1 + l ** 2 / U)
    disc = G * G - 4 * l * c
    if disc < 0:
        return 'discriminant'
    delta = root(disc)[1]
    lo = max(F(1), J * V * (H + K * V * V) / (G * (U + L)),
             2 * c / (G + delta))
    # (HV-lambda)/H = V-j0/K has this lower bound.
    dv = max(F(0), V - b / (h * K))
    upper = []
    if l > 0:
        upper.append((G + delta) / (2 * l))
    if dv > 0:
        upper.append((1 + b * v / h) / dv)
    if not upper:
        return None
    hi = min(upper)
    if hi < lo:
        return 'bounds'

    def abe(r):
        # Both lower bounds in (8) decrease with r.
        return (H * l > W * (r - 1) and
                (U + h * L) * r < (B + V) * g
                + K * H * dv * (u + l * l) / (W * r))

    if abe(hi):
        return 'ABE'
    # Remove any initial interval on which (8) is already true.
    if abe(lo):
        right = hi
        for _ in range(10):
            mid = (right + lo) / 2
            if abe(mid):
                lo = mid
            else:
                right = mid
    if lo <= 1:
        return None

    # Check (9) on what is left. First bound a and xi.
    a = L / (lo - 1)
    if a >= u:
        return None
    xi = l / U
    # Bound M once by direct substitution, once by maximizing
    # (r-1-xi)/(K+r^2+K xi) over all r > 1+xi.
    t1 = (hi - 1 - xi) / (K + lo ** 2 + K * xi)
    t2 = 1 / (2 * (1 + xi + root((1 + xi) ** 2 + K * (1 + xi))[0]))
    M = (1 + k * v * min(t1, t2)) / J
    # Lower bound on w*t of the note. Hence M*(w/t) < lambda.
    wt = 2 / (k * (1 + root(1 - 4 / (b * k))[1]))
    if M >= wt or M * max(v, a) >= w:
        return None
    # p and y, with r constrained as above.
    p, P = l / (W * (hi + k)), L / (w * (lo + K))
    y, Y = (lo - 1) / (lo + k), (hi - 1) / (hi + K)
    if P * (max(b, v, a) + L / J) >= 1 or k >= 4 * B * H:
        return None
    z = v - y * (1 - b * P) / (1 + b * P ** 2)
    if (1 + k * Y) * z - B * p >= u:
        return None
    return 'ACE'


def main():
    stats = Counter()
    stack = [(tuple(map(F, (3, 25, '4/25', '29/4', '1/25', 1))), 0)]
    depth = 0
    while stack:
        box, i = stack.pop()
        depth = max(depth, i)
        reason = certify(*box)
        if reason is not None:
            stats[reason] += 1
            continue
        if i >= 45:
            raise RuntimeError(f'unproved box {box}')
        j = 2 * (i % 3)
        m = (box[j] + box[j + 1]) / 2
        stack.append((box[:j + 1] + (m,) + box[j + 2:], i + 1))
        stack.append((box[:j] + (m,) + box[j + 1:], i + 1))
    print(sum(stats.values()), 'boxes, maximum depth', depth)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
