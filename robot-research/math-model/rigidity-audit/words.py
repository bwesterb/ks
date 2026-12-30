"""Generate signed projection words for the four-untouched calculation.

The monomials use the twelve positive factors of 024d. A physical line is
numbered 2*i or 2*i+1 with i=3 for the extra pair. Its orientation is fixed.
"""
from functools import cache
from math import gcd


def mul(*args):
    return tuple(map(sum, zip(*args)))


def inv(a):
    return tuple(-i for i in a)


@cache
def primitive(a):
    g = gcd(*a) or 1
    reduced = tuple(i//g for i in a)
    return min(reduced, inv(reduced))


def div(a, *args):
    return mul(a, *(inv(b) for b in args))


ONE = (0,)*12
R, T, RP, TP, RTP, F, X, Y, A, B, C, D = tuple(
    tuple(int(i == j) for j in range(12)) for i in range(12))
N = (ONE, R, mul(R, T))
M = (mul(R, TP), RTP, RP)
HALF = primitive(M[0])


def placements(g, half):
    # g=-1 means there is no relevant extra pair.
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        if half and j == 0:
            continue
        axes = (i, j, k) if g < 0 else (i, j, k, 3)
        if g < 0:
            yield axes, (0, 3, 2)
        elif g == j:
            yield axes, (0, 3, 2, 1)
            yield axes, (0, 3, 2, 2)
        else:
            yield axes, (0, 3, 2, 0 if g == k else 3)


def geometry(g, axes, turns):
    """Derive squared cosines from projections on z_i and R z_i."""
    heights = tuple(div(M[i], N[i]) for i in axes[:3])
    if g >= 0:
        u, w = (g+1) % 3, (g+2) % 3
        a = mul(A, R) if g else A
        b = mul(B, R) if g else B
        d = mul(D, R) if g == 2 else D
        cosines = {
            u: (div(mul(F, N[g]), a), div(mul(X, X, N[u], N[w]), a)),
            w: (div(mul(Y, Y, F, N[g], N[u], N[w]), M[u], M[w], a),
                div(mul(b, b), M[u], M[w], a)),
            g: (div(mul(N[u], d, d, F), M[u], M[g], a),
                div(mul(N[w], N[g], C, C), M[u], M[g], a))
        }
    steps = {}
    for p, i in enumerate(axes):
        for q in range(p+1, len(axes)):
            j = axes[q]
            perp = (turns[p] + turns[q]) % 2
            if j == 3:
                e = cosines[i][perp]
            else:
                top = mul(F, N[3-i-j]) if perp else mul(N[i], N[j])
                e = div(top, M[i], M[j])
            steps[p, q] = steps[q, p] = e
    return heights, steps


def root_choices(half):
    return ('+', '-') if half else ('+', '-', '0', '2')


def signs(a, b, choice):
    """Signs of the root at the first letter. The final root has opposite sign."""
    if choice in ('0', '2'):
        return (1, -1) if {a, b} <= {1, int(choice)} else ()
    s = 1 if choice == '+' else -1
    if (a, b) == (1, 1):
        return (1, -1)
    if (a, b) == (0, 1):
        return (s,)
    if (a, b) == (1, 2):
        return (-s,)
    return ()


def physical(axes, turns, orientation, sign, visits):
    out = []
    for p, power, price in visits:
        turn = (turns[p] + orientation) % 4
        line = 2*axes[p] + turn % 2
        positive = (sign == 1) == (turn < 2)
        out.append((line, power if positive else inv(power), price))
    return tuple(out)


@cache
def words(g, half, axes, turns, budget):
    heights, steps = geometry(g, axes, turns)
    choices = root_choices(half)
    out = []

    def extend(w, powers):
        a, b = w[0], w[-1]
        if len(w) >= 2 and b != 3 and w <= w[::-1]:
            if any(signs(a, b, choice) for choice in choices):
                discount = set()
                if {a, w[1]} == {0, 2}:
                    discount.add(1)
                if {w[-2], b} == {0, 2}:
                    discount.add(len(w)-2)
                visits = tuple((w[i], powers[i], 1 if i in discount else 2)
                               for i in range(1, len(w)-1))
                price = sum(c for _, _, c in visits) + 2*(g >= 0 and 3 not in w)
                intrinsic = half and any(axes[p] == 0 and
                                         (c == 1 or primitive(z) in (ONE, HALF))
                                         for p, z, c in visits)
                if price <= budget and not intrinsic:
                    eq = primitive(mul(powers[-1], heights[b]))
                    out.append((w, eq, visits, price))
        if len(w) < 2 + (budget+2)//2:
            for q in range(len(axes)):
                if q != b:
                    extend((*w, q), (*powers, mul(powers[-1], steps[b, q])))

    for p in range(3):
        extend((p,), (heights[p],))
    return tuple(out)
