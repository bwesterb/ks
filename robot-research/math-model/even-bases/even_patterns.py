"""057zzam and 057zzan. Check the two remaining duals by integer arithmetic."""
from functools import lru_cache
from itertools import combinations
import sys


class Poly(dict):
    """Sparse polynomials over Z in a,b,c. Missing terms have coefficient zero."""
    def __init__(self, value=0):
        super().__init__()
        if isinstance(value, int):
            if value:
                self[0, 0, 0] = value
        else:
            self.update((m, n) for m, n in value.items() if n)

    def __add__(self, other):
        p = self.copy()
        for m, n in Poly(other).items():
            p[m] = p.get(m, 0) + n
        return Poly(p)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -n for m, n in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        p = {}
        other = Poly(other)
        for (i, j, k), n in self.items():
            for (r, s, t), h in other.items():
                m = i + r, j + s, k + t
                p[m] = p.get(m, 0) + n*h
        return Poly(p)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        z = Poly(1)
        for _ in range(n):
            z = z*self
        return z

    def coeff(self, k):
        return Poly({(r, s, 0): n for (r, s, t), n in self.items() if t == k})

    def degree(self):
        return max((k for i, j, k in self), default=-1)

    def vanish(self, cubic):
        """Pseudo-divide in c using powers of the nonvanishing leading term."""
        p = self
        while p.degree() >= 3:
            d = p.degree()
            p = cubic.coeff(3)*p - p.coeff(d)*c**(d-3)*cubic
            assert p.degree() < d
        return not p

    def at_11(self):
        return sum((n*c**k for (i, j, k), n in self.items()), Poly())


a, b, c = [Poly({m: 1}) for m in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]


def dot(u, v):
    return sum((x*y for x, y in zip(u, v)), Poly())


def cross(u, v):
    return tuple(u[i-2]*v[i-1] - u[i-1]*v[i-2] for i in range(3))


def edges(line):
    assert ord(line[0])-63 == 27 and len(line) == 60
    bits = ((ord(x)-63) >> k & 1 for x in line[1:] for k in reversed(range(6)))
    return {(i, j) for j in range(27) for i in range(j) if next(bits)}


def coordinates(E):
    free = {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, a, 1),
            5: (b, 0, 1), 9: (c, -1, a)}
    nbs = {i: sorted(j for j in range(27) if (min(i,j), max(i,j)) in E)
           for i in range(27)}
    v = {}
    for i, p in free.items():
        assert i not in v
        v[i] = tuple(map(Poly, p))
        while True:
            for j in range(27):
                earlier = [k for k in nbs[j] if k in v]
                if j not in v and len(earlier) >= 2:
                    v[j] = cross(v[earlier[0]], v[earlier[1]])
                    break
            else:
                break
    assert len(v) == 27
    return v


def bases(E):
    return {t for t in combinations(range(27), 3)
            if set(combinations(t, 2)) <= E}


def impossible(E):
    v = coordinates(E)
    assert {(18, 19), (21, 22)} <= E
    Q = (a*a*b-a*c)**2 + 2*a*a*b*b-a*b*c+c*c+a*a+b*b*c*c+b*b
    assert dot(v[19], v[18]) == -(a+b*c)*(a*a*b-a*c+b)*Q
    assert dot(v[22], v[21]) == -(a+b*c)*(a*a+1)**2*(a*b-c)*Q
    print('first dual excluded')


def cyclic(E):
    U = [(0, 1, 2), (25, 26, 24), (9, 3, 11), (8, 19, 17), (15, 10, 5),
         (13, 7, 20), (16, 14, 4), (6, 12, 18), (23, 22, 21)]
    V = [(u[0], U[(i+2)%9][1], U[(i+6)%9][2]) for i, u in enumerate(U)]
    assert {tuple(sorted(t)) for t in U+V} == bases(E)
    assert set().union(*(set(combinations(sorted(t), 2)) for t in U+V)) == E
    # A colouring is a perfect matching of the cubic dual. Two disjoint
    # matchings prescribe the third and thus a named three-colouring.
    matches = set()

    def rec(i, seen, chosen):
        if i == 9:
            matches.add(frozenset(chosen))
        else:
            for v in U[i]:
                j, = (j for j, t in enumerate(V) if v in t)
                if j not in seen:
                    rec(i+1, seen | {j}, chosen | {v})

    rec(0, set(), set())
    count = sum(x.isdisjoint(y) for x in matches for y in matches)
    print('second dual cyclic, matchings', len(matches), 'proper colours', count)
    assert (len(matches), count) == (45, 132)


@lru_cache(None)
def power(m, k):
    # Reuse variable c as the positive parameter t in the transformed domain.
    return (b*(a*a*(1+c)+c))**k * (a*(1+c))**(m-k)


def transform(p):
    d = p.degree()
    q = {}
    for (i, j, k), n in p.items():
        for (r, s, t), h in power(d, k).items():
            m = i+r, j+s, t
            q[m] = q.get(m, 0) + h*n
    return Poly(q)


def definite(p):
    q = transform(p)
    return bool(q) and (max(q.values()) < 0 or min(q.values()) > 0)


def distinct(E, v):
    pairs = set(combinations(range(27), 2))
    sure = {e for e in pairs-E if definite(dot(v[e[0]], v[e[1]]))}
    pending = sorted(pairs-E-sure)
    print('undecided dot products', pending)
    assert len(pending) < 9
    for i in range(27):
        assert any(i in e for e in sure)
    for i, j in pairs:
        assert any((tuple(sorted((k, x))) in E and tuple(sorted((k, y))) in sure)
                   for k in range(27) for x, y in ((i, j), (j, i)))
    print('all pairs separated')


def family(E):
    h = a*a+1
    A = -(h*h+a*a*b*b)
    B = a*b*(3*a**4+a*a*b*b+5*a*a+b*b+3)
    C = -a*a*h*(3*b*b*h+1)
    D = a*b*h*h*(b*b*h+1)
    F = A*c**3+B*c*c+C*c+D
    disc = B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D
    assert disc and all(i%2 == j%2 == k == 0 and n < 0
                        for (i, j, k), n in disc.items())
    print('strictly negative discriminant with', len(disc), 'terms')
    H = transform(F)
    assert H.degree() == 3 and H.coeff(0)
    assert all(n < 0 if k == 3 else n > 0 for (i, j, k), n in H.items())
    v = coordinates(E)
    assert (21, 22) in E and dot(v[22], v[21]) == c*c*(a+b*c)*F
    residual = {(i, j) for i, j in E if dot(v[i], v[j])}
    assert residual == {(18, 19), (21, 22), (22, 23), (24, 25), (24, 26), (25, 26)}
    for i, j in residual:
        assert dot(v[i], v[j]).vanish(F)
    print('all six edge identities verified')
    distinct(E, v)

    P = -F.at_11()
    assert P == 5*c**3-13*c*c+14*c-12
    prime = next(p for p in (7, 11, 13, 17, 19, 23, 29, 31)
                 if all((5*x**3-13*x*x+14*x-12) % p for x in range(p)))
    print('special cubic irreducible modulo', prime)
    u = [tuple(x.at_11() for x in v[i]) for i in range(27)]
    for i, j in combinations(range(27), 2):
        assert any(not x.vanish(P) for x in cross(u[i], u[j]))
        assert dot(u[i], u[j]).vanish(P) == ((i, j) in E)
    print('27 distinct rays,', len(E), 'perpendicularities,', len(bases(E)), 'bases')


if __name__ == '__main__':
    assert __debug__
    bad, good = (edges(line.strip()) for line in sys.stdin)
    impossible(bad)
    cyclic(good)
    family(good)
