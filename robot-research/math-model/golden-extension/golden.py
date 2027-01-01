"""Exact positions of bases supported by the thirteen rays of 105b.

Use integral pairs (a,b) for a+b*phi. Use pairs of triples (u,v) for
u + sqrt(d)*v over this ring. At d = 0 the second triple vanishes.
The metric throughout is diag(phi, phi^2, 1). Run with assertions.
"""
from functools import cache
from itertools import combinations
from math import gcd, isqrt

O, U, PHI = (0, 0), (1, 0), (0, 1)
ZERO = O, O, O
METRIC = PHI, (1, 1), U
GOLDEN = (-3, 4)
SUPPORTS = {
    O: "aci acj aeg aej ail ajl bdh bdk bfg bfk bhm bkm cei cej dfh dfk egl eil fgm fhm",
    (6, 3): "ace bdf",
    (5, 4): "aei bfh",
    (9, 8): "ael bfm",
    GOLDEN: "cdj cdk",
}


def add(*args):
    return tuple(map(sum, zip(*args)))


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    a, b = x
    c, e = y
    return a*c + b*e, a*e + b*c + b*e


def conj(x):
    return x[0] + x[1], -x[1]


def sign(x):
    if x == O:
        return 0
    a, b = x
    c = 2*a + b
    if c < 0:
        return -sign(neg(x))
    return 1 if b >= 0 or c*c > 5*b*b else -1


def root(x):
    """Integral square root in Q(sqrt(5)), or None."""
    a, b = x
    n = a*a + a*b - b*b
    if n < 0 or isqrt(n)**2 != n:
        return None
    for k in (isqrt(n), -isqrt(n)):
        s, t = 2*a + b + 2*k, 2*a + b - 2*k
        if s < 0 or t < 0 or t % 5:
            continue
        for e in (isqrt(t//5), -isqrt(t//5)):
            y = (isqrt(s) - e)//2, e
            if mul(y, y) == x:
                return y
    return None


def scale(c, x):
    return tuple(mul(c, z) for z in x)


def plus(x, y):
    return tuple(map(add, x, y))


def dot(x, y):
    return add(*(mul(m, mul(i, j)) for m, i, j in zip(METRIC, x, y)))


def cross(x, y):
    def minor(i, j):
        det = add(mul(x[i], y[j]), neg(mul(x[j], y[i])))
        return mul(mul(METRIC[i], METRIC[j]), det)
    return minor(1, 2), minor(2, 0), minor(0, 1)


def normal(d, x):
    """Clear the first nonzero coordinate and take primitive integers."""
    a, b = x
    f, g = next((i, j) for i, j in zip(a, b) if i != O or j != O)
    h = conj(add(mul(f, f), neg(mul(d, mul(g, g)))))
    y = (scale(h, plus(scale(f, a), scale(neg(mul(d, g)), b))) +
         scale(h, plus(scale(f, b), scale(neg(g), a))))
    k = gcd(*(z for v in y for z in v))
    if next(z for v in y for z in v if z) < 0:
        k = -k
    y = tuple((v//k, w//k) for v, w in y)
    return y[:3], y[3:]


def perpendicular(d, x, y):
    a, b = x
    c, e = y
    return (add(dot(a, c), mul(d, dot(b, e))) == O and
            add(dot(a, e), dot(b, c)) == O)


def common(x, y):
    return normal(O, (cross(x, y), ZERO))[0]


def poles():
    p = {'a': (U, U, U), 'c': (U, O, O), 'h': (O, U, O), 'l': (O, O, U)}
    for i, j, k in "fac kah mal ghk img dim jgi bjl edk".split():
        p[i] = common(p[j], p[k])
    words = "chl dim ghk gij af ak am be bj bl cf de ek fj lm".split()
    edges = {"".join(t) for w in words for t in combinations(w, 2)}
    assert len(set(p.values())) == 13
    assert {i+j for i, j in combinations(sorted(p), 2) if dot(p[i], p[j]) == O} == edges
    assert "".join(i for i in sorted(p) if sign(conj(dot(p[i], p[i]))) < 0) == "cdjk"
    return dict(sorted(p.items()))


P = poles()


def mate(d, i, x):
    return normal(d, tuple(cross(P[i], t) for t in x))


def support(x):
    return "".join(i for i in P if all(dot(t, P[i]) == O for t in x))


def placements(i, j, k):
    p, q, r = P[i], P[j], P[k]
    if any(dot(x, y) == O for x, y in combinations((p, q, r), 2)):
        return
    a = common(p, q)
    b = common(p, a)

    def form(x):
        return add(mul(dot(x, q), dot(x, r)), neg(mul(dot(x, x), dot(q, r))))

    A, C = form(a), form(b)
    B = add(form(plus(a, b)), neg(A), neg(C))
    assert A != O
    delta = add(mul(B, B), neg(mul((4, 0), mul(A, C))))
    if sign(delta) < 0:
        return
    z = plus(scale(mul((2, 0), A), b), scale(neg(B), a))
    if (t := root(delta)) is not None:
        d = O
    else:
        d, = [e for e in SUPPORTS if e != O and root(mul(delta, e)) is not None]
        t = root(mul(delta, d))
    for h in {t, neg(t)}:
        # Projective root z + sqrt(delta) a, with either sign.
        if d == O:
            x = normal(O, (plus(z, scale(h, a)), ZERO))
        else:
            x = normal(d, (scale(d, z), scale(h, a)))
        if x[0] in P.values() and x[1] == ZERO:
            continue
        triple = x, mate(d, j, x), mate(d, k, x)
        if any(u in P.values() and v == ZERO for u, v in triple):
            continue
        assert all(perpendicular(d, u, v) for u, v in combinations(triple, 2))
        assert "".join(map(support, triple)) == i+j+k
        assert all((v == ZERO) == (d == O) for u, v in triple)
        yield d, triple


@cache
def bases():
    for d in SUPPORTS:
        if d != O:
            assert sign(d) > 0 and root(d) is None
            assert (sign(conj(d)) < 0) == (d == GOLDEN)
    out = {d: {} for d in SUPPORTS}
    for w in combinations(P, 3):
        for d, triple in placements(*w):
            out[d].setdefault("".join(w), []).append(triple)
    for d, words in SUPPORTS.items():
        assert list(out[d]) == words.split()
        assert all(len(set(ts)) == (1 if d == O else 2) for ts in out[d].values())
    return out


if __name__ == "__main__":
    for d, rows in bases().items():
        print(d, sum(map(len, rows.values())), *rows)
