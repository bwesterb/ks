"""Completions with v selected in the larger zero-extra-pair calculation."""
from functools import cache
from itertools import combinations
from math import isqrt

from bounds import factors
from words import F, M, N, ONE, div, inv, mul, primitive


@cache
def angle(line, other):
    """Sign and squared cosine in the fixed directions z_i and R z_i."""
    i, j = line//2, other//2
    if line == other:
        return 1, ONE
    if i == j:
        return 0, ONE
    if line % 2 == other % 2:
        return -1, div(mul(N[i], N[j]), M[i], M[j])
    sign = 1 if (line % 2 == 1) == ((j-i) % 3 == 1) else -1
    return sign, div(mul(F, N[3-i-j]), M[i], M[j])


def binary(line, z):
    return ((line, 1, z), (line, -1, inv(z)))


def check(box, states):
    assert box.g == -1 and not box.half and states
    orbit = [tuple((2*i + j % 2, 1 if j < 2 else -1, div(M[i], N[i])) for i in range(3))
             for j in range(4)]
    singles = [(q, (line, -sign, inv(z))) for b in orbit for q in b for line, sign, z in [q]]

    @cache
    def compatible(a, b):
        l, s, x = a
        p, t, y = b
        d, e = angle(l, p)
        return s*t*d >= 0 or not box.possible(mul(x, y, e))

    def colourings(rows):
        if not rows:
            yield ()
            return
        rows.sort(key=len)
        for x in rows[0]:
            rest = [tuple(y for y in row if compatible(x, y)) for row in rows[1:]]
            for tail in colourings(rest):
                yield (x, *tail)

    def another_pair(rows):
        # A new pair that blocks this witness must occur among its projections.
        chosen = next(colourings(rows))
        for line in range(6):
            powers = {1: set(), -1: set()}
            for p, sign, z in chosen:
                d, e = angle(p, line)
                if d:
                    powers[sign*d].add(mul(z, e))
            for x in powers[1]:
                if any(box.possible(mul(x, y)) for y in powers[-1]):
                    assert next(colourings(rows + [binary(line, x)]))

    scale = 10**6

    @cache
    def bound(e, upper):
        """A lower or upper bound for scale times the square root of a monomial."""
        n = m = 1
        for i, k in enumerate(e):
            d = max(map(sum, factors(-1, False)[i]))
            if k > 0:
                n *= (box.high if upper else box.low)[i]**k
                m *= box.w**(d*k)
            elif k < 0:
                m *= (box.low if upper else box.high)[i]**(-k)
                n *= box.w**(-k*d)
        return isqrt(n*scale**2//m) + int(upper)

    @cache
    def dangerous(a, b):
        l, s, x = a
        p, t, y = b
        d, e = angle(l, p)
        sign = d*s*t
        u = mul(x, y)
        return bound(u, True) - sign*bound(mul(u, e), sign < 0) >= 2*scale

    def new_horizontal(rows, equations):
        # Two witnesses demanding opposite signs for a long projection suffice.
        seen = set()
        for chosen in colourings(rows):
            possible = set()
            for a in chosen:
                line, sign, z = a
                if z == ONE or primitive(z) in equations or bound(z, True) <= scale:
                    continue
                if any(dangerous(a, b) for b in chosen):
                    possible.add((line, sign))
            if not possible:
                return True
            if len(possible) == 1:
                line, sign = next(iter(possible))
                if (line, -sign) in seen:
                    return True
                seen.add((line, sign))
        return False

    @cache
    def test(paid, equations):
        rows = orbit + [binary(line, z) for line, z in paid]
        spare = 19 - 2*len(paid)
        assert spare in (1, 3)
        for more in combinations(singles, spare):
            assert next(colourings(rows + list(more)))
        if spare == 3:
            for extra in singles:
                another_pair(rows + [extra])
            assert new_horizontal(rows, equations)

    for pairs, equations in states:
        assert all(c == 2 for _, _, c in pairs)
        test(tuple(sorted((line, min(powers)) for line, powers, _ in pairs)), equations)
