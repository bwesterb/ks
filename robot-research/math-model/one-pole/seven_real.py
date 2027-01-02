"""109g. Twenty-four cap witnesses for seven arbitrary additions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt


def orbit(k, l):
    return sorted({x for p in permutations((k, l, l))
                   for s in product([-1, 1], repeat=3)
                   if (x := tuple(a*b for a, b in zip(p, s))) > (0, 0, 0)})


P = orbit(3, 1) + orbit(5, 2)
FULL = (1 << len(P))-1
Z = set(orbit(2, 1)) | {x for x in product(range(-1, 2), repeat=3)
                         if x > (0, 0, 0)}
REPS = [(0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 2)]


def add(x, y):
    return x[0]+y[0], x[1]+y[1], x[2]+y[2]


def mul(x, b):
    return x[0]*b, x[1]*b, x[2]*b


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]


def norm(x):
    return dot(x, x)


def cross(x, y):
    return (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])


def line(x):
    d = gcd(*x)
    if x < (0, 0, 0):
        d = -d
    return tuple(i//d for i in x)


@lru_cache(None)
def orientations(x):
    m, u, v = norm(x), 0, 0
    for i, p in enumerate(P):
        h = dot(x, p)
        if 2*h*h > m*norm(p):
            if h > 0:
                u |= 1 << i
            else:
                v |= 1 << i
    return u, v


def hits(*controls):
    """Poles strictly selecting all positive combinations of the controls."""
    a = b = FULL
    for x in controls:
        c, d = orientations(x)
        a &= c
        b &= d
    return a | b


def loss(*basis):
    m = FULL
    for x in basis:
        m &= ~hits(x)
    return m


def checks():
    assert len(P) == 24 and len(Z) == 25
    D = set()
    for x, y in combinations(Z, 2):
        v = line(cross(x, y))
        if not dot(x, y):
            assert v in Z and loss(x, y, v) == 0
        if v not in Z:
            D.add(v)
    assert len(D) == 72

    # An internal vertex of a component of mixed pairs belongs to D.
    L = {x: {line(cross(x, p)): p for p in Z if not dot(x, p)} for x in D}
    assert all(not set(neighbours) & Z for neighbours in L.values())
    covers = {loss(p, x, y) for x, r in L.items() for y, p in r.items()}
    clusters = {frozenset([x]) for x in D}
    numbers = []
    for _ in range(2, 8):
        clusters = {c | {y} for c in clusters for x in c & D
                    for y in L[x] if y not in c}
        numbers.append(len(clusters))
        for c in clusters:
            mask = 0
            for x, y in combinations(c, 2):
                if not dot(x, y) and (p := line(cross(x, y))) in Z:
                    mask |= loss(x, y, p)
            assert any(mask & m == mask for m in covers)
    print("mixed components from a fixed vertex", numbers)

    # Disjoint pure bases with a path of two mixed edges between them.
    paths = tries = 0
    for p, q in combinations(Z, 2):
        w = line(cross(p, q))
        if w in Z:
            continue
        a, b = line(cross(p, w)), line(cross(q, w))
        assert not {a, b} & Z
        paths += 1
        for r in Z:
            tries += 1
            c, d = line(cross(a, r)), line(cross(b, r))
            if dot(c, d):
                continue
            U = {w, a, b, c, d, line(cross(a, c)), line(cross(b, d))}
            assert len(U) < 7 or U & Z
    print("paths, bridge tests", paths, tries)


def pencils(p):
    """Two line segments whose rays cover p-perp, with norm squared >= 1."""
    a = line(next(cross(p, e) for e in [(1, 0, 0), (0, 1, 0)]
                  if cross(p, e) != (0, 0, 0)))
    b = cross(p, a)
    for i, j in ((a, b), (b, a)):
        yield add(i, mul(j, -1)), add(i, j)


def mixed(p, q=None):
    """One mixed basis or two on different rays of one pure basis."""
    def test(x, z, depth):
        a, b = cross(p, x), cross(p, z)
        X = hits(x, z)
        R = FULL ^ (hits(p) | X | hits(a, b))
        if q is None:
            if R.bit_count() <= 8:
                return 1
        else:
            c, e = cross(x, q), cross(z, q)
            Y = hits(c, e)
            S = FULL ^ (hits(q) | Y | hits(cross(q, c), cross(q, e)))
            third = hits(cross(x, c), add(cross(x, e), cross(z, c)), cross(z, e))
            U = FULL ^ (X | Y | third)
            if (R | S | U).bit_count() <= 14:
                return 1
        assert depth < 16
        m = add(x, z)
        return 1 + test(mul(x, 2), m, depth+1) + test(m, mul(z, 2), depth+1)

    return sum(test(x, z, 0) for x, z in pencils(p))


def adjacent(p):
    """One mixed basis and an arbitrary second basis sharing the new ray."""
    def test(x, z, s, t, depth):
        # The endpoints of the two parameters use common denominator k.
        k = 1 << depth
        a, b = cross(x, p), cross(z, p)
        X = hits(x, z)
        R = FULL ^ (hits(p) | X | hits(a, b))
        M = hits(*(add(mul(p, k*k), mul(w, j))
                   for w in (a, b) for j in (s, t)))
        L = hits(*(add(mul(w, k*k), mul(p, -i*j))
                   for w, i in ((a, norm(x)), (add(a, b), 2*dot(x, z)), (b, norm(z)))
                   for j in (s, t)))
        U = FULL ^ (X | M | L)
        if (R | U).bit_count() <= 11:
            return 1
        assert depth < 16
        m = add(x, z)
        return 1 + sum(test(y, w, i, j, depth+1)
                       for y, w in ((mul(x, 2), m), (m, mul(z, 2)))
                       for i, j in ((2*s, s+t), (s+t, 2*t)))

    return sum(test(x, z, -1, 1, 0) for x, z in pencils(p))


def rotation(w, x, y, z):
    return ((w*w+x*x-y*y-z*z, 2*(x*y-z*w), 2*(x*z+y*w)),
            (2*(x*y+z*w), w*w+y*y-x*x-z*z, 2*(y*z-x*w)),
            (2*(x*z-y*w), 2*(y*z+x*w), w*w+z*z-x*x-y*y))


def actions():
    for perm in permutations(range(3)):
        for y, z in product([-1, 1], repeat=2):
            yield [1 << P.index(line((p[perm[0]], y*p[perm[1]], z*p[perm[2]])))
                   for p in P]


def maximal(values):
    out = []
    for m in sorted(set(values), key=int.bit_count, reverse=True):
        if all(m & v != m for v in out):
            out.append(m)
    return out


def arbitrary():
    """Any one basis loses at most nine. No three bases lose all 24."""
    large = set()
    counts = [0, 0]

    def visit(x, y, z, depth, left, targets):
        s = 1 << depth
        if y > x+2 or abs(z) > y+2:
            return
        counts[int(targets is not None)] += 1
        R = rotation(s, x, y, z)
        n = s*s+x*x+y*y+z*z
        bound = {m: n*((isqrt(m*(1 << 40)//2)+1)*s+isqrt(12*m*(1 << 40))+1)
                 >> (20+depth) for m in (11, 33)}
        L = [i for i in left if all(abs(dot(row, P[i])) <= bound[norm(P[i])]
                                   for row in R)]
        if targets is None:
            if len(L) < 8:
                return
            if depth == 10:
                assert len(L) <= 9
                large.add(tuple(L))
                return
        else:
            h = sum(1 << i for i in L)
            if not any(a & h == a for a in targets):
                return
            assert depth < 12
        for i, j, k in product((-1, 1), repeat=3):
            visit(2*x+i, 2*y+j, 2*z+k, depth+1, L, targets)

    for sign in (-1, 1):
        visit(1, 1, sign, 2, range(24), None)
    M = maximal(sum(g[i] for i in h) for g in actions() for h in large)
    C = maximal(a | b for a, b in combinations(M, 2) if (a | b).bit_count() >= 15)
    targets = [FULL ^ m for m in C]
    # The target list includes all symmetry images, so the third
    # basis can again be tested just on the fundamental region.
    for sign in (-1, 1):
        visit(1, 1, sign, 2, range(24), targets)
    print("arbitrary bases, box counts", counts)
    print("large masks by size", Counter(map(int.bit_count, M)))
    print("targets by size", Counter(map(int.bit_count, targets)))


if __name__ == "__main__":
    assert __debug__
    checks()
    print("single, adjacent, two attachments",
          sum(mixed(p) for p in REPS), sum(adjacent(p) for p in REPS),
          sum(mixed(p, q) for p in REPS for q in Z if q != p and dot(p, q)))
    arbitrary()
