"""109c. Exact upper and lower bounds on the number of majority rounds."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
DATA = HERE.parent.parent / 'experiments/local-minimality'
SCALE = 10**8


def dot(x, y):
    """Elements of Z[sqrt(2)] are pairs, vectors are triples of pairs."""
    return (sum(a*c + 2*b*d for (a, b), (c, d) in zip(x, y)),
            sum(a*d + b*c for (a, b), (c, d) in zip(x, y)))


def sign(x):
    a, b = x
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    return (1 if a > 0 else -1) * (1 if a*a > 2*b*b else -1)


def square(x):
    a, b = x
    return a*a + 2*b*b, 2*a*b


def mask(S):
    return sum(1 << i for i in S)


def minimal(masks):
    result = []
    for r in sorted(set(masks), key=int.bit_count):
        if all(r & t != t for t in result):
            result.append(r)
    return result


def step(M):
    """Minimal errors after one more round. Repeated inputs give old errors."""
    R = set(M)
    for a, b, c in combinations(M, 3):
        w = (a & b) | (b & c) | (a & c)
        if not w:
            return [0]
        R.add(w)
    return minimal(R)


def depth(M):
    for d in range(9):
        if 0 in M:
            return d
        M = step(M)
    raise AssertionError("insufficient witnesses")


def hitting_sets(edges):
    M = [0]
    for e in edges:
        if all(r & e for r in M):
            continue
        M = minimal(v for r in M for v in
                    ([r] if r & e else [r | (1 << i) for i in range(e.bit_length())
                                       if e >> i & 1]))
    return M


class Family:
    def __init__(self, name):
        m, *lines = (DATA/(name+'.txt')).read_text().splitlines()
        assert int(m) == 2
        self.V = []
        for line in lines:
            w = list(map(int, line.split()))
            assert len(w) == 6
            self.V.append(tuple(zip(w[::2], w[1::2])))
        self.geometry()

    @classmethod
    def integers(cls, triples):
        f = cls.__new__(cls)
        f.V = [tuple((a, 0) for a in v) for v in triples]
        f.geometry()
        return f

    def geometry(self):
        self.X = set(range(len(self.V)))
        self.G = [[dot(x, y) for y in self.V] for x in self.V]
        assert all(self.G[i][i][1] == 0 for i in self.X)
        self.N = [self.G[i][i][0] for i in sorted(self.X)]
        self.A = [{j for j in self.X if not sign(row[j])} for row in self.G]
        self.B = [frozenset((i, j, k)) for i, j, k in combinations(sorted(self.X), 3)
                  if j in self.A[i] and k in self.A[i] & self.A[j]]

    def choices(self, bases, forbidden=frozenset()):
        if not bases:
            yield frozenset()
            return
        b = min(bases, key=lambda b: len(b-forbidden))
        for i in b-forbidden:
            for s in self.choices([a for a in bases if i not in a], forbidden | self.A[i]):
                yield s | {i}

    def deletions(self):
        for i in sorted(self.X):
            B = [b for b in self.B if i not in b]
            loose = self.X - {i} - set().union(*B)
            for S in self.choices(B):
                free = sorted(loose - set().union(*(self.A[j] for j in S)))
                for k in range(len(free)+1):
                    for extra in combinations(free, k):
                        if all(b not in self.A[a] for a, b in combinations(extra, 2)):
                            yield {i}, S | set(extra)

    def singles(self):
        for b in self.B:
            for S in self.choices([a for a in self.B if a != b]):
                assert b.isdisjoint(S)
                yield set(), S

    def poles(self, limit):
        """One integer witness per strict cap mask from a finite grid."""
        caps = {}
        for p in product(range(-limit, limit+1), repeat=3):
            if p < (0, 0, 0) or gcd(*p) != 1:
                continue
            h = sum(t*t for t in p)
            w = [(t, 0) for t in p]
            T = 0
            for i, x in enumerate(self.V):
                a, b = square(dot(x, w))
                c = sign((2*a - h*self.N[i], 2*b))
                if not c:
                    break
                if c > 0:
                    T |= 1 << i
            else:
                caps.setdefault(T, p)
        return caps

    @lru_cache(None)
    def kind(self, i, j):
        a, b = square(self.G[i][j])
        k = self.N[i]*self.N[j]
        if (8*a, 8*b) == (3*k, -2*k):
            return 1
        if (4*a, 4*b) == (k, 0):
            return 2
        return 0

    @lru_cache(None)
    def bad(self, i, j, k):
        T = ((i, j), (j, k), (k, i))
        return (sign(self.G[i][j])*sign(self.G[j][k])*sign(self.G[k][i]) < 0
                or sorted(self.kind(a, b) for a, b in T) == [1, 1, 2])

    @lru_cache(None)
    def lower(self, i, j):
        """Floor of the absolute normalised product times SCALE."""
        a, b = square(self.G[i][j])
        k = self.N[i]*self.N[j]
        lo, hi = 0, SCALE+1
        while hi-lo > 1:
            t = (lo+hi)//2
            if sign((a*SCALE**2 - k*t*t, b*SCALE**2)) >= 0:
                lo = t
            else:
                hi = t
        return lo

    @lru_cache(None)
    def forced(self, i, j, z):
        if sign(self.G[i][j])*sign(self.G[i][z])*sign(self.G[j][z]) <= 0:
            return False
        # Coefficients a/20,b/20 in the two-positive, one-zero certificate.
        for a, b in ((20, 20), (20, 10), (10, 20), (16, 16), (15, 15),
                     (24, 12), (12, 24), (16, 12), (12, 16), (22, 12), (12, 22)):
            assert a+b > 20
            bound = (SCALE*(400 + a*a + b*b)
                     + 2*a*b*(self.lower(i, j)+1)
                     - 40*a*self.lower(i, z) - 40*b*self.lower(j, z))
            if 2*bound < SCALE*(a+b-20)**2:
                return True
        return False

    def audit(self, cases, caps):
        histogram, pieces, joint = Counter(), Counter(), Counter()
        covered = set()
        for deleted, S in cases:
            Z = self.X - S - deleted - set().union(*(self.A[i] for i in S))
            T = mask(S)
            used = T | mask(Z)
            upper = depth(minimal((m ^ T) & used for m in caps))
            E = [mask(t) for t in combinations(sorted(S), 3) if self.bad(*t)]
            E.extend(mask((i, j, z)) for i, j in combinations(sorted(S), 2)
                     for z in Z if self.forced(i, j, z))
            lower = depth(hitting_sets(E))
            assert upper == lower, (deleted, S, lower, upper)
            h = len({tuple(sign(self.G[i][j])*sign(self.G[i][min(S)]) for j in sorted(S))
                     for i in sorted(S)})
            if not upper:
                covered.update(deleted)
            histogram[upper] += 1
            pieces[h] += 1
            joint[h, upper] += 1
        if any(deleted for deleted, _ in cases):
            assert covered == self.X
        print('  depth', sorted(histogram.items()), 'components', sorted(pieces.items()))
        print('  joint', sorted(joint.items()))


if __name__ == '__main__':
    for name in ('ck31', 'peres33'):
        f = Family(name)
        assert not list(f.choices(f.B))
        caps = f.poles(10)
        print(name, len(f.B), 'bases,', len(caps), 'sampled cap masks')
        for get in (f.deletions, f.singles):
            cases = list(get())
            print(get.__name__, len(cases))
            f.audit(cases, caps)
