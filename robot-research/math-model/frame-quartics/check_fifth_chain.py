"""Sharp forced chain in 101w. Integer Bernstein tests and rational enclosures."""
from collections import defaultdict
from fractions import Fraction as Fr
from functools import reduce
from itertools import combinations, product
from math import comb, lcm

from check_arc_five import I, add, dot, mul, project, unit

assert __debug__
P_LO, P_HI = Fr(".6445796405805860"), Fr(".6445796405805861")
A_LO, A_HI = Fr("1.0960815"), Fr("1.0960817")
B_LO, B_HI = Fr("1.1956787"), Fr("1.1956790")


class Poly(dict):
    """Integer coefficients keyed by the exponents of a,b,s."""
    def __init__(self, x):
        if isinstance(x, int):
            x = {(0, 0, 0): x} if x else {}
        super().__init__(x)

    def __add__(self, other):
        row = self.copy()
        for k, v in Poly(other).items():
            row[k] = row.get(k, 0) + v
        return Poly({k: v for k, v in row.items() if v})

    __radd__ = __add__

    def __mul__(self, other):
        row = defaultdict(int)
        for (x, y, z), u in self.items():
            for (i, j, k), v in Poly(other).items():
                row[x+i, y+j, z+k] += u*v
        return Poly({k: v for k, v in row.items() if v})

    __rmul__ = __mul__

    def __pow__(self, k):
        return reduce(lambda t, _: t*self, range(k), Poly(1))

    def __sub__(self, other):
        return self + other*(-1)

    def __rsub__(self, other):
        return other + self*(-1)


def expression():
    a, b, s = [Poly({tuple(int(i == j) for j in range(3)): 1}) for i in range(3)]
    D = (1+a*a)**2
    E = 1+b*b
    d = D+s*(1-a*a)
    e = D*E+s*(1-a*a-2*a*b)
    X, Y, Z = 1+s, E+s, D+s
    return (D*Y*Z + 3*d*e)**3 - 27*d*e*(D*X*Z-d*d)*(D*E*Y*Z-e*e)


F = expression()
assert len(F) == 420
assert tuple(max(i[j] for i in F) for j in range(3)) == (24, 6, 6)


def coefficients(p):
    """Bernstein tables for the seven q coefficients, at a common integer scale."""
    sigma = 1/p**2 - 1
    n, m = sigma.numerator, sigma.denominator
    C = defaultdict(int)
    for (i, j, k), v in F.items():
        for q in range(k, 7):
            C[i, j, q] += v*comb(6-k, q-k)*n**k*m**(6-k)
    L = lcm(*(comb(d, i) for d in (24, 6) for i in range(d+1)))
    return [[[C[i, j, q]*(L//comb(24, i))*(L//comb(6, j))
              for j in range(7)] for i in range(25)] for q in range(7)]


def split_row(row):
    """de Casteljau halving. Multiply both children by 2**degree."""
    left, right = [], []
    while row:
        left.append(row[0] << (len(row)-1))
        right.append(row[-1] << (len(row)-1))
        row = [x+y for x, y in zip(row, row[1:])]
    return left, right[::-1]


def split(table, axis):
    if axis == 0:
        table = list(zip(*table))
    left, right = zip(*(split_row(v) for v in table))
    if axis == 0:
        left, right = list(zip(*left)), list(zip(*right))
    return left, right


def check(table, local=False):
    """Certify strict positivity, optionally excluding a specified interior box."""
    depth = count = 0

    def visit(W, dep, a0, a1, b0, b1):
        nonlocal depth, count
        count += 1
        depth = max(depth, dep)
        if min(min(row) for row in W) > 0:
            return
        if local and (A_LO/(1+A_LO) <= a0 and a1 <= A_HI/(1+A_HI)
                      and B_LO/(1+B_LO) <= b0 and b1 <= B_HI/(1+B_HI)):
            return
        assert dep < 70
        left, right = split(W, dep % 2)
        if dep % 2 == 0:
            m = (a0+a1)/2
            visit(left, dep+1, a0, m, b0, b1)
            visit(right, dep+1, m, a1, b0, b1)
        else:
            m = (b0+b1)/2
            visit(left, dep+1, a0, a1, b0, m)
            visit(right, dep+1, a0, a1, m, b1)

    visit(table, 0, Fr(0), Fr(1), Fr(0), Fr(1))
    return count, depth


def hessian(i, j):
    """Bounds for the three second derivatives on the small box."""
    lo = hi = Fr(0)
    for (x, y, z), c in F.items():
        if x < i or y < j:
            continue
        w = 2*c*comb(x, i)*comb(y, j) if i*j == 0 else c*x*y
        u = w*A_LO**(x-i)*B_LO**(y-j)*(1/P_HI**2-1)**z
        v = w*A_HI**(x-i)*B_HI**(y-j)*(1/P_LO**2-1)**z
        lo += min(u, v)
        hi += max(u, v)
    return lo, hi


def polynomial_checks():
    a, b = Fr("1.0960816063"), Fr("1.1956788467")
    assert sum(c*a**i*b**j*(1/P_LO**2-1)**k
               for (i, j, k), c in F.items()) < -Fr(1, 10**9)
    print("monotonicity", [check(W) for W in coefficients(Fr(".62"))[:6]])
    print("upper endpoint", check(coefficients(P_HI)[6]))
    print("localisation", check(coefficients(P_LO)[6], local=True))
    assert hessian(2, 0)[0] > 25_000_000
    assert hessian(0, 2)[0] > 6_000_000
    assert max(map(abs, hessian(1, 1))) < 5_000_000


def sharp():
    a, b, p = I(A_LO, A_HI), I(B_LO, B_HI), I(P_LO, P_HI)
    R = (I(1)/(p*p)-1).sqrt()
    A = (I(1), I(0), I(0))
    B = unit((I(1), R, I(0)))
    U = unit((I(1), R/(1+a*a), R*a/(1+a*a)))
    V = unit((I(1), R/(1+b*b), -R*b/(1+b*b)))
    D = (1+a*a)*(1+a*a)
    W = unit((I(1), R*(1-a*a)/D, 2*R*a/D))
    x, y, z = dot(B, W), dot(V, W), dot(B, V)
    l, m = (I(1)/(x*x)-1).sqrt(), (I(1)/(y*y)-1).sqrt()
    c = (3+z/(x*y))/(3*l*m)
    f, g = project(B, W), mul(-1, project(V, W))
    assert Fr(".69") < c.lo <= c.hi < Fr(".70")
    assert Fr("-.76") < dot(f, g).lo <= dot(f, g).hi < Fr("-.75")
    X = unit(add(W, mul(c*l, unit(add(mul(2*c, f), g)))))
    Y = unit(add(W, mul(-c*m, unit(add(f, mul(2*c, g))))))
    rays, extra = [A, B], {(11, 14)}
    for j, k, h in [(0, 1, U), (0, 1, V), (0, 2, W), (1, 8, X), (5, 8, Y)]:
        extra.update(((j, len(rays)+1), (k, len(rays)+2)))
        rays.extend([h, project(rays[k], h), project(rays[j], h)])
    return rays, extra


def geometry_checks():
    rays, extra = sharp()
    for _, _, normal in rays[2:]:
        assert normal.lo > Fr(".08") or normal.hi < -Fr(".08")  # 101y §6
    bases = [tuple(range(i, i+3)) for i in range(2, 17, 3)]
    edges = extra | {e for b in bases for e in combinations(b, 2)}
    contacts = {j for i, j in extra if i < 2}
    assert len(contacts) == 6
    for j in set(range(2, 17)) - contacts:
        q = dot(rays[0], rays[j])*dot(rays[1], rays[j])
        assert q.lo > Fr(".15")  # 101za §1
    for i, j in combinations(range(17), 2):
        a = dot(rays[i], rays[j])
        assert max(abs(a.hi), abs(a.lo)) < Fr(".94")
        if (i, j) in edges:
            assert a.lo <= 0 <= a.hi  # exact identity proved in 101w
        else:
            assert a.lo > Fr(".05") or a.hi < -Fr(".05")
    assert bases == [b for b in combinations(range(17), 3)
                     if set(combinations(b, 2)) <= edges]

    def count(on, required=bases, conflicts=extra):
        return sum(not (set(combinations(on+t, 2)) & conflicts)
                   for t in product(*required))

    counts = [count(on) for on in [(), (0,), (1,), (0, 1)]]
    assert counts == [126, 21, 26, 0]
    assert all(count((0, 1), conflicts=extra-{e}) for e in extra)
    assert all(count((0, 1), required=[x for x in bases if x != b]) for b in bases)
    print("rays", len(rays), "bases", len(bases), "extras", len(extra))
    print("states 00 10 01 11", *counts)


if __name__ == "__main__":
    polynomial_checks()
    geometry_checks()
