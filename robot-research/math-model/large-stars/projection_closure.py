"""057zzb. Realise the three rigid patterns and verify their closures.

Scalars are integer pairs (a,b) for a+b sqrt(d), including b=0 when d=0.
Use homogeneous coordinates in a diagonal metric, one factor of the Gram
diagonal of a basis absorbed into each coordinate.
"""
from itertools import combinations, combinations_with_replacement
from math import gcd

from projection_gram import data, verify


# d, free Gram parameters up to scale, active closure sizes, horizontal
# count, number of colourings, |B|, exceptional paths, number of bases
# consisting of two members of B and an old ray.
CASES = {
    0: (13, [(107,0),(-2,5),(63,3)], [16,23,26,28], 28, 1200, 859, 0, 16),
    43: (3, [(11,0),(1,2)], [17,24,27,28], 24, 404, 660, 4, 38),
    45: (0, [(55,0),(1,0)], [17,24,28,32,38], 38, 736, 1302, 32, 56),
}


class Geometry:
    def __init__(self,index):
        self.d, z = CASES[index][:2]
        n, contexts, edges = data(index)
        dot = verify(index)

        def B(i,j):
            x = dot(i,j)
            return tuple(sum(v*z[k[0]][s] for k,v in x.items()) for s in (0,1))

        assert all(self.positive(B(i,i)) for i in range(-1,n))
        t = next(e for e in contexts if len(e) == 3)
        self.D = [B(i,i) for i in t]
        self.w = [self.times(self.D[(j+1)%3],self.D[(j+2)%3]) for j in range(3)]
        P = self.times(self.D[0],self.w[0])

        def coords(i):
            return tuple(B(i,x) for x in t)

        self.old = [self.line(coords(i)) for i in range(n)]
        self.Y = self.line(coords(-1))
        assert len(set(self.old) | {self.Y}) == n+1
        for i,j in combinations_with_replacement(range(-1,n),2):
            assert self.dot(coords(i),coords(j)) == self.times(P,B(i,j))
            if 0 <= i < j:
                assert ((i,j) in edges) == self.perp(self.old[i],self.old[j])
        for i,j in edges:
            s = tuple(x+y for x,y in zip(B(i,i),B(j,j)))
            assert (s == B(-1,-1)) == ((i,j) in contexts)
        if index == 45:
            assert self.D == [(330,0),(110,0),(165,0)]
        for e in contexts:
            assert all(tuple(map(sum, zip(*(coords(i)[j] for i in e)))) == coords(-1)[j]
                       for j in range(3))

    def times(self,a,b):
        x,y = a
        u,v = b
        return x*u+self.d*y*v, x*v+y*u

    def positive(self,a):
        x,y = a
        if not self.d:
            assert not y
        return x*x > self.d*y*y if x > 0 and y < 0 else (
            x > 0 or y > 0 and self.d*y*y > x*x)

    def line(self,x):
        a,b = next(t for t in x if any(t))
        z = [self.times(t,(a,-b)) for t in x]
        g = gcd(*(u for t in z for u in t))
        if a*a < self.d*b*b:
            g = -g
        return tuple((u//g,v//g) for u,v in z)

    def dot(self,x,y):
        return tuple(map(sum,zip(*(self.times(self.times(a,b),w)
                                   for a,b,w in zip(x,y,self.w)))))

    def perp(self,x,y):
        return self.dot(x,y) == (0,0)

    def cross(self,x,y):
        v = []
        for i in range(3):
            j,k = (i+1)%3,(i+2)%3
            a,b = self.times(x[j],y[k])
            u,t = self.times(x[k],y[j])
            v.append(self.times(self.D[i],(a-u,b-t)))
        return self.line(v)

    def close(self,index):
        Y = self.Y
        A = set(self.old)
        for v in CASES[index][2]:
            assert len(A) == v
            new = set()
            for x,y in combinations(A,2):
                if self.perp(x,y):
                    u = self.cross(x,y)
                    if not self.perp(u,Y):
                        new.add(u)
            for x in A:
                new.add(self.cross(self.cross(x,Y),x))
            A.update(new)
        assert len(A) == v
        H = set()
        for x in A:
            y = self.cross(Y,x)
            H.update([y,self.cross(Y,y)])
        R = A | H | {Y}
        assert len(R) == len(A)+len(H)+1
        assert all(not self.perp(x,Y) for x in A)
        assert all(self.perp(x,Y) for x in H)
        assert all(self.cross(x,y) in R for x,y in combinations(R,2) if self.perp(x,y))
        return sorted(A), sorted(H)


def colourings(G,active,h):
    """Select exactly one per triple, with Y omitted and forced zero."""
    R = active+h
    old = range(len(R))
    adj = [sum(1 << j for j,y in enumerate(R) if G.perp(x,y)) for x in R]
    tri = [sum(1 << x for x in t) for t in combinations(old,3)
           if all(adj[x] >> y & 1 for x,y in combinations(t,2))]
    tri.extend((1 << x) | (1 << y) for x,y in combinations(range(len(active),len(R)),2)
               if adj[x] >> y & 1)
    assert all(any(t >> i & 1 for t in tri) for i in old)

    def choose(s,b):
        opt = [t & ~b for t in tri if not t & s]
        if not opt:
            yield s
            return
        t = min(opt,key=int.bit_count)
        while t:
            p = t & -t
            t ^= p
            x = p.bit_length()-1
            yield from choose(s | p,b | adj[x])

    return list(choose(0,0))


def check(index):
    G = Geometry(index)
    active,h = G.close(index)
    R = active+h
    old = range(len(R))
    cs = colourings(G,active,h)
    full = (1 << len(cs))-1
    on = [sum(1 << k for k,s in enumerate(cs) if s >> j & 1) for j in old]
    assert all(0 < v < full for v in on)

    B = set()
    for x,y in combinations(R,2):
        u = G.cross(x,y)
        if u != G.Y and not G.perp(u,G.Y) and u not in R:
            B.add(u)
    B = sorted(B)
    incident = [[] for _ in R]
    allow = []
    for a,x in enumerate(B):
        L = full
        for j,y in enumerate(R):
            if G.perp(x,y):
                L &= ~on[j]
                incident[j].append(a)
        assert L
        allow.append(L)

    # In a path the middle label is old or horizontal.
    exceptional = 0
    for j,k in combinations(old,2):
        a = [x for x in incident[j] if not G.perp(B[x],R[k]) and not allow[x] & on[k]]
        b = [x for x in incident[k] if not G.perp(B[x],R[j]) and not allow[x] & on[j]]
        for x in a:
            for y in b:
                if G.perp(B[x],B[y]):
                    exceptional += 1
                    m = G.cross(B[x],B[y])
                    assert m not in R and m != G.Y and not G.perp(m,G.Y)

    pairs = [(j,x,y) for j in old for x,y in combinations(incident[j],2)
             if G.perp(B[x],B[y])]
    for (j,x,y),(k,z,w) in combinations(pairs,2):
        assert (on[j] & on[k] or on[j] & (allow[z] | allow[w])
                or on[k] & (allow[x] | allow[y]))
    result = len(h), len(cs), len(B), exceptional, len(pairs)
    assert result == CASES[index][3:]
    print('active', len(active), 'horizontal, colourings, B, exceptions, bases', result)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for index in CASES:
        check(index)
