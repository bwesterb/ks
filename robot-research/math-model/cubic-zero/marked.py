"""Exact checks for the 23 rays in 091. Standard Python, no graph input."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


class Q(tuple):
    """Elements of Q[z] / (z^6 - z^2 - 4), constant term first."""
    def __new__(cls, a):
        if isinstance(a, (int, Fraction)):
            a = (a,)
        c = list(a)
        for k in range(len(c)-1, 5, -1):
            c[k-6] += 4*c[k]
            c[k-4] += c[k]
        return tuple.__new__(cls, (c + [0]*6)[:6])

    def __bool__(self):
        return any(self)

    def __neg__(self):
        return Q(-a for a in self)

    def __add__(self, other):
        return Q(a+b for a,b in zip(self,Q(other)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-Q(other))

    def __mul__(self, other):
        coefficients = [0]*11
        for i,a in enumerate(self):
            if a:
                for j,b in enumerate(Q(other)):
                    if b:
                        coefficients[i+j] += a*b
        return Q(coefficients)

    __rmul__ = __mul__


z = Q([0,1])
x = z*z
s = (x+1)*Fraction(1,2)
p = z*s
t = (x*x+1)*Fraction(1,2)

R = [
    (1,0,0),    (0,z,1),    (0,1,0),    (x,0,1),
    (z*t,1,-z), (1,p,p*p),  (1,0,t),    (t,p*s,-1),
    (0,0,1),    (-p,1,-z),  (2,z,-x),   (1,t*z,-x),
    (-z,2,x*z), (1,p,0),    (p,-1,0),   (p,-1,-x*p),
    (1,p,-x),   (1,p,z*p),  (0,1,-z),   (1,0,-x),
    (s,-p*s,1), (-z*t,2*s,z), (x,z,1)
]
R = [tuple(map(Q,r)) for r in R]
BASES = ((0,1,18),(0,2,8),(1,9,10),(2,3,19),(3,11,12),
         (4,5,20),(6,7,21),(8,13,14),(9,13,15),(14,16,17))
EXTRA = ((1,4),(2,6),(3,15),(3,16),(4,6),(5,11),(5,14),
         (7,9),(7,12),(10,17),(16,21),(18,22),(19,22),(20,22),(21,22))


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def graph():
    assert len(R) == 23
    assert all(any(v) for v in R)
    edges = set()
    for i,j in combinations(range(23),2):
        assert any(cross(R[i],R[j]))
        if not dot(R[i],R[j]):
            edges.add((i,j))
    triples = tuple(b for b in combinations(range(23),3)
                    if all(e in edges for e in combinations(b,2)))
    assert triples == BASES
    spare = edges - {e for b in triples for e in combinations(b,2)}
    assert sorted(spare) == list(EXTRA)
    assert len(edges) == 45
    return edges


def choices(edges, triples, selected=frozenset()):
    """Enumerate just choices lying on triples plus any initial prescription."""
    for b in triples:
        if selected.isdisjoint(b):
            for i in b:
                if all((min(i,j),max(i,j)) not in edges for j in selected):
                    yield from choices(edges,triples,selected | {i})
            return
    yield selected


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    edges = graph()
    ones = frozenset([22])
    assert not list(choices(edges,BASES,ones))
    solutions = list(choices(edges,BASES))
    assert len(set(solutions)) == len(solutions) == 74
    types = Counter(sum(1 << (i-18) for i in a if 18 <= i <= 21) for a in solutions)
    assert set(types) == set(range(1,16))
    print('45 pairs, 10 bases, 74 colourings')
    print('Multiplicities for masks 1 through 15',*[types[i] for i in range(1,16)])
    with_v = lambda bs: next(choices(edges,bs,ones),None) is not None
    assert all(with_v([c for c in BASES if c != b]) for b in BASES)
    assert all(with_v([b for b in BASES if i not in b]) for i in range(22))
    assert [e for e in EXTRA if not list(choices(edges-{e},BASES,ones))] == [(16,21)]
    # Orienting the active rays is unnecessary. The normal to the
    # projection in X-perp is the cross product with X.
    h = [cross(R[22],w) for w in R[:18]]
    same = []
    for i,j in combinations(range(18),2):
        assert dot(h[i],h[j])
        if not any(cross(h[i],h[j])):
            same.append((i,j))
    assert same == [(0,1),(2,3),(4,5),(6,7),(6,16),(7,16)]
    print('All deletions and horizontal projections verified')


if __name__ == '__main__':
    main()
