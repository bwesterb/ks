"""An isolated maximiser with a matching matrix bound for 088j."""
from itertools import combinations, product
from pathlib import Path

from six_overlap import INSTANCE, PAIRS, CONTACTS, add, projected, positive_definite

assert __debug__
S = 10**65
RADIUS = S//10**35


class Interval:
    """Closed interval [l/S,h/S], with integer endpoints after scaling."""
    def __init__(self, l, h):
        assert l <= h
        self.l, self.h = l, h

    def __neg__(self):
        return Interval(-self.h, -self.l)

    def __add__(self, b):
        b = interval(b)
        return Interval(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if isinstance(b, int):
            return Interval(self.l*b, self.h*b) if b >= 0 else -self*(-b)
        a = (self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h)
        return Interval(min(a)//S, -(-max(a)//S))

    __rmul__ = __mul__

    def excludes_zero(self):
        return self.l > 0 or self.h < 0

    def __truediv__(self, b):
        b = interval(b)
        assert b.excludes_zero()
        return self * Interval(S*S//b.h, -(-S*S//b.l))


def interval(x):
    if isinstance(x, int):
        return Interval(S*x, S*x)
    assert isinstance(x, Interval)
    return x


class Dual:
    """One column of the interval Jacobian at a time."""
    def __init__(self, x, dx=0):
        self.x, self.dx = interval(x), interval(dx)

    def __neg__(self):
        return Dual(-self.x, -self.dx)

    def __add__(self, b):
        b = dual(b)
        return Dual(self.x+b.x, self.dx+b.dx)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if isinstance(b, int):
            return Dual(self.x*b, self.dx*b)
        return Dual(self.x*b.x, self.dx*b.x+self.x*b.dx)

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = dual(b)
        x = self.x/b.x
        return Dual(x, (self.dx-x*b.dx)/b.x)


def dual(x):
    return x if isinstance(x, Dual) else Dual(x)


def enclose(J, y):
    """Enclose the solutions of all systems in the interval box."""
    n = len(y)
    assert all(len(row) == n for row in J) and len(J) == n
    A = [list(row)+[v] for row, v in zip(J, y)]
    for i in range(n):
        best = max(range(i, n), key=lambda k: abs(A[k][i].l+A[k][i].h))
        A[i], A[best] = A[best], A[i]
        assert A[i][i].excludes_zero()
        for k in range(i+1, n):
            t = A[k][i]/A[i][i]
            for j in range(i+1, n+1):
                A[k][j] -= t*A[i][j]
    out = [None]*n
    for i in reversed(range(n)):
        b = A[i][-1]-sum(A[i][j]*out[j] for j in range(i+1, n))
        out[i] = b/A[i][i]
    return out


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def projection(u, z):
    c = dot(u, z)/dot(z, z)
    return tuple(c*t for t in z)


def geometry(q):
    x, y, u, v, t, a, b, d, r = q
    A, B = (x, y, 1), (u*r, v*r, r)
    z = [(1, 0, 0), (0, y, 1), (0, 1, 0), (x, 0, 1), (1, a, -a*y), None,
         (0, 1, t), None, (1, b, -b*y), None, (d, 1, -d*x), None]
    z[7] = tuple(s-h for s, h in zip(B, projection(B, z[6])))
    for i, j in [(4, 2), (8, 3), (10, 7)]:
        z[i+1] = cross(z[j], z[i])
    equations = [dot(cross(z[i], z[i+1]), V) for i, V in [(4, A), (8, B), (10, B)]]
    equations.append(dot(A, A)-dot(B, B))
    C = []
    for V, indices in [(A, (1, 3, 5, 6, 7, 8, 9, 10, 11)),
                       (B, (0, 1, 2, 3, 4, 5, 7, 9, 11))]:
        C.extend(projection(V, z[i]) for i in indices)
        C.append(V)
    return equations, C, z+[A, B]+[cross(z[i], z[j]) for i, j in PAIRS]


def components(M, C):
    for i, row in enumerate(M):
        for j in range(3):
            if (i, j) not in [(10, 1), (10, 2), (12, 2)]:
                yield sum(a*w[j] for a, w in zip(row, C))


def operator(p, co):
    d, X, _, zeros, _ = projected(*INSTANCE, -1)
    assert d == 20 and len(co) == len(zeros)
    M = [[0]*d for _ in range(d)]
    for x in X:
        add(M, x, x, p)
    add(M, X[0], X[1], -2)
    for (x, y), w in zip(zeros, co):
        add(M, x, y, w)
    return M


def matrix(Z, I, fixed):
    co = [Z[0]*0+k for k in fixed]
    for j, a in zip(I, Z[10:]):
        co[j] = a
    return operator(Z[9], co)


def evaluate(Z, I, fixed):
    w, C, _ = geometry(Z[:9])
    return w+list(components(matrix(Z, I, fixed), C))


def solve():
    lines = (Path(__file__).parent / 'six_extreme.txt').read_text().splitlines()
    I = list(map(int, lines[0].split()))
    fixed = [interval(int(x))/10**6 for x in lines[1].split()]
    center = [interval(int(x))/10**45 for x in lines[2:]]
    assert len(set(I)) == len(I) == 51 and len(center) == 61
    box = [a+Interval(-RADIUS, RADIUS) for a in center]
    f = evaluate(center, I, fixed)
    cols = []
    for j in range(len(center)):
        arguments = [Dual(a, int(i == j)) for i, a in enumerate(box)]
        cols.append([v.dx for v in evaluate(arguments, I, fixed)])
    steps = enclose(list(zip(*cols)), f)
    assert all(-RADIUS < v.l <= v.h < RADIUS for v in steps)
    return box, matrix(box, I, fixed)


def check_elimination():
    d, X, Y, _, _ = projected(*INSTANCE, -1)
    assert d == 20 and X == [[(9, -1)], [(19, -1)]]
    for a, copies in enumerate([(1, 3, 5, 6, 7, 8, 9, 10, 11),
                                (0, 1, 2, 3, 4, 5, 7, 9, 11)]):
        for i in range(12):
            if i in copies:
                assert Y[a][i] == [(10*a+copies.index(i), -1)]
            else:
                assert i % 2 == 0
                assert Y[a][i] == [(10*a+copies.index(i+1), 1), *X[a]]


def continuum(box):
    # Decrease u by s. Keep the four pairs 01, 23, 45, 67, recomputing 7.
    def delta(f, g, h):
        return dot(cross(f, g), h)*dot(cross(f, g), h) - 4*dot(f, g)*dot(g, h)*dot(h, f)

    for k in range(40):
        q = [dual(x) for x in box[:9]]
        q[2] -= Dual(Interval(S*k//100, S*(k+1)//100), 1)
        _, _, z = geometry(q)
        for i, j in [(1, 3), (3, 7)]:
            assert delta(z[i], z[j], z[13]).dx.l > 0
    q = box[:9]
    q[2] -= interval(2)/5
    _, _, z = geometry(q)
    A, B = z[12:14]
    assert (10**6*dot(A, B)*dot(A, B)-719**2*dot(A, A)*dot(B, B)).h < 0


def transfers(z, E):
    # A selected, B zero. No two compatible rays can block both leaves
    # of a basis through B. Use just the 20 rays of the obstruction here.
    B = z[13]
    for i, j in combinations([k for k in range(20) if k != 13], 2):
        if (i, j) not in E:
            d = dot(z[i], z[j])*dot(B, B)-dot(z[i], B)*dot(z[j], B)
            assert d.excludes_zero()


def check():
    check_elimination()
    box, M = solve()
    _, C, z = geometry(box[:9])
    assert len(z) == 20
    # The rows 10,12,19 of C are lower triangular with nonzero diagonal.
    for j, i in enumerate([10, 12, 19]):
        assert C[i][j].excludes_zero()
        for a in C[i][j+1:]:
            assert interval(a).l == interval(a).h == 0
    # A principal submatrix on the other 17 rows is positive definite.
    keep = [i for i in range(20) if i not in (10, 12, 19)]
    lower = []
    for i in keep:
        row = [interval(M[i][j]) for j in keep]
        v = [x.l for x in row]
        v[keep.index(i)] -= sum(x.h-x.l for x in row)
        lower.append(v)
    assert all(list(a) == b for a, b in zip(zip(*lower), lower))
    positive_definite(lower)
    E = set(PAIRS+CONTACTS)
    for k, (i, j) in enumerate(PAIRS):
        E.update([(i, 14+k), (j, 14+k), (12+k//3, 14+k)])
    for i, j in combinations(range(20), 2):
        assert any(interval(a).excludes_zero() for a in cross(z[i], z[j]))
        x = interval(dot(z[i], z[j]))
        assert x.excludes_zero() == ((i, j) not in E)
    assert all(E.intersection(combinations(pick, 2)) for pick in product(*PAIRS))
    continuum(box)
    transfers(z, E)
    p = box[9]
    assert p.l > 738*S//1000 and p.h < S
    assert (dot(z[12], z[13])-p*dot(z[12], z[12])).excludes_zero() is False
    print('overlap between', p.l, 'and', p.h, 'in units of 10^-65')


if __name__ == '__main__':
    check()
