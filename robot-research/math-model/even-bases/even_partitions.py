"""057zzas. Two partitions of 30 rays with no common basis.
Read graph6 from the even-dual enumerator or the sign checker.
"""
from itertools import combinations
import sys
from even_patterns import Poly, a, b, c, cross, dot


lists = [
    '012 39C 4EG 5AF 6DI 7BJ 8HK LMN OPQ RST 034 156 278 9AB CDL EFO GHR IPS JMT KNQ',
    '012 39B 4EG 5AF 6CI 7DJ 8HK LMN OPQ RST 034 156 278 9AL BCD EFO GHR IPS JMT KNQ',
    '012 39B 4EG 5AF 6CH 7DJ 8IK LMN OPQ RST 034 156 278 9AL BCD EFO GMR HIS JPT KNQ',
    '012 39B 4DF 5AE 6CH 7GJ 8IK LMN OPQ RST 034 156 278 9AL BCO DER FGP HIS JMT KNQ',
    '012 39B 4DF 5AE 6HJ 7CI 8GK LMN OPQ RST 034 156 278 9AL BCO DER FGP HIS JMQ KNT',
    '012 39B 4DF 5AH 6EJ 7CI 8GK LMR NOS PQT 034 156 278 9AL BCN DEM FGP HIQ JKO RST'
]


def edges(line):
    return {e for s in line.split() for e in combinations(sorted(int(x, 30) for x in s), 2)}


def read(line):
    n = ord(line[0])-63
    assert n == 30 and len(line) == 74
    bits = ((ord(x)-63) >> k & 1 for x in line[1:] for k in reversed(range(6)))
    return {(i, j) for j in range(30) for i in range(j) if next(bits)}


def partition(E):
    B = [frozenset(t) for t in combinations(range(30), 3)
         if all(e in E for e in combinations(t, 2))]
    assert len(B) == 20
    colour = {B[0]: 0}
    queue = [B[0]]
    while queue:
        t = queue.pop()
        for u in B:
            if t == u or not t & u:
                continue
            if u not in colour:
                colour[u] = 1-colour[t]
                queue.append(u)
            elif colour[u] == colour[t]:
                return None
    assert len(colour) == 20
    U, V = ([t for t in B if colour[t] == v] for v in (0, 1))
    for L in U, V:
        assert len(L) == 10 and set.union(set(), *L) == set(range(30))
    return U, V


def coordinates(E, free):
    v = {}
    adj = {i: sorted(j for j in range(30) if (min(i, j), max(i, j)) in E)
           for i in range(30)}
    for i, p in free.items():
        assert i not in v
        v[i] = tuple(map(Poly, p))
        while True:
            for j in range(30):
                earlier = [k for k in adj[j] if k in v]
                if j not in v and len(earlier) >= 2:
                    v[j] = cross(v[earlier[0]], v[earlier[1]])
                    break
            else:
                break
    assert len(v) == 30
    return v


def transform(p, num, den):
    m = p.degree()
    return sum((p.coeff(k)*num**k*den**(m-k) for k in range(m+1)), Poly())


def impossible(E, index):
    v = coordinates(E, {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, a, 1),
                        5: (b, 0, 1), 9: (c, -1, a)})
    assert {(3, 9), (0, 3), (1, 5), (5, 10), (9, 10)} <= E
    Q = (a*a*b-a*c+b)**2+a*a+b*b*c*c+c*c
    if index == 0:
        assert (27, 28) in E
        # Exact division in c by a+bc. Each leading coefficient
        # contains a factor b, removed by decreasing the exponent.
        p = dot(v[28], v[27])
        f = Poly()
        while p:
            k = p.degree()
            assert k >= 1
            q = Poly({(r, s-1, k-1): n for (r, s, _), n in p.coeff(k).items()})
            assert min(s for r, s, j in q) >= 0
            f += q
            p -= q*(a+b*c)
            assert p.degree() < k
        assert dot(v[28], v[27]) == (a+b*c)*f
        for num, den in ((-c, 1), (a*b*c, 1+c), (a*b+c, 1)):
            t = transform(f, num, den)
            assert t and (min(t.values()) > 0 or max(t.values()) < 0)
        assert transform(f, a*b, 1)
    if index == 1:
        assert (28, 29) in E
        f = a*a*Q + a*a*c*c + a*a+c*c
        assert dot(v[29], v[28]) == -b*c**3*(a*a+c*c+1)**2*(b*b+1)**2*(Q-a*a)**2*f
    if index == 3:
        assert (27, 28) in E
        h = a*a*b-a*c+b
        assert dot(v[28], v[27]) == (a*a+1)**2*(a*b-c)*h*c*(a+b*c)*(b*b+1)**2*(Q+c*c)
        # h divides every component of v18.
        assert all(not transform(p, b*(a*a+1), a) for p in v[18])
        assert all(not transform(p, a*b, 1) for p in v[25])
    print('excluded', index+1)


def rem(p, f):
    assert f
    while p and p.degree() >= f.degree():
        d = p.degree()
        p = f.coeff(f.degree())*p - p.coeff(d)*c**(d-f.degree())*f
        assert p.degree() < d
    return p


def coprime(p, q):
    while q:
        p, q = q, rem(p, q)
    return p.degree() == 0


def example(E, index):
    free = {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, 1, 1)}
    if index == 2:
        f = c**3-9*c*c+8*c-12
        free[5] = (1, 0, 1)
        free[9] = (c, -1, 1)
        l, r = 8, 9
    elif index == 4:
        f = 9*c**4-76*c**3+64*c*c-64*c+64
        free[5] = (1, 0, 2)
        free[7] = (-81*c**3+756*c*c-968*c+192, 1120, 0)
        free[9] = (c, -1, 1)
        l, r = 0, 1
    else:
        assert index == 5
        f = 5*c**6+22*c**5+21*c**4+16*c**3-28*c*c-136*c-100
        free[7] = (-435*c**5-1514*c**4-317*c**3-912*c*c+3826*c+8672, 1640, 0)
        free[9] = (c, -1, 1)
        free[13] = (1, 1, 1)
        l, r = 0, 2
    evaluate = lambda x: sum(n*x**k for (i, j, k), n in f.items())
    assert evaluate(l)*evaluate(r) < 0
    v = coordinates(E, free)
    # Pseudo-remainders differ from exact remainders only by a nonzero
    # scale. Reduce coordinates for each ray by the same number of steps.
    def reduce_vector(t):
        while max(p.degree() for p in t) >= f.degree():
            d = max(p.degree() for p in t)
            t = tuple(f.coeff(f.degree())*p - p.coeff(d)*c**(d-f.degree())*f
                      for p in t)
        return t
    v = [reduce_vector(v[i]) for i in range(30)]
    for i, j in combinations(range(30), 2):
        assert any(coprime(f, p) for p in cross(v[i], v[j]))
        p = dot(v[i], v[j])
        if (i, j) in E:
            assert not rem(p, f)
        else:
            assert coprime(f, p)
    U, V = partition(E)
    labels = [[j for j, t in enumerate(V) if u & t] for u in U]
    colours = []

    def choose(i, selected):
        if i == 10:
            colours.append(selected)
        else:
            for j in labels[i]:
                if not V[j] & selected:
                    choose(i+1, selected | (U[i] & V[j]))

    choose(0, set())
    count = sum(x.isdisjoint(y) for x in colours for y in colours)
    print('placement', index+1, len(colours), count, labels)


if __name__ == '__main__':
    assert __debug__
    if sys.argv[1:] == ['--filter']:
        for line in sys.stdin:
            if ord(line[0])-63 == 30 and partition(read(line.strip())):
                print(line.strip())
    else:
        graphs = [edges(line) for line in lists]
        if sys.argv[1:] != ['--standalone']:
            assert not sys.argv[1:]
            assert graphs == [read(line.strip()) for line in sys.stdin]
        for i, E in enumerate(graphs):
            if i in (0, 1, 3):
                impossible(E, i)
            else:
                example(E, i)
