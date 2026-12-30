"""Finite extension test for the two 20-ray examples, using Q(t) with t^4+2t²=1."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import gcd

from smaller_components import ex
from integer_zero import R


def mul(u,v):
    a,b,c,d = u
    p,q,r,s = v
    x,y,z = b*s+c*r+d*q, c*s+d*r, d*s
    return (a*p+x-2*z, a*q+b*p+y,
            a*r+b*q+c*p-2*x+5*z, a*s+b*r+c*q+d*p-2*y)


def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))


def canonical(x):
    # Multiply by a scalar making the first nonzero entry rational.
    p = next(w for w in x if w != ex.ZERO)
    a,b,c,d = p
    t = (a,-b,c,-d)
    r,u,s,v = mul(t,p)
    assert u == v == 0
    m = mul(t,(r-2*s,0,-s,0))
    factor,z1,z2,z3 = mul(m,p)
    assert factor and z1 == z2 == z3 == 0
    raw = [mul(m,w) for w in x]
    g = gcd(*(a for w in raw for a in w))
    if factor < 0:
        g = -g
    return tuple(tuple(a//g for a in w) for w in raw)


def cross(u,v):
    a,b,c = u
    x,y,z = v
    return canonical((sub(mul(b,z),mul(c,y)), sub(mul(c,x),mul(a,z)),
                      sub(mul(a,y),mul(b,x))))


def perpendicular(u,v):
    return all(a+b+c == 0 for a,b,c in zip(*(mul(x,y) for x,y in zip(u,v))))


def bits(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m -= b


def bases(g):
    return [(1<<i)|(1<<j)|(1<<k)
            for i,t in enumerate(g) for j in bits(t & ((1<<i)-1))
            for k in bits(t & g[j] & ((1<<j)-1))]


def covered(T):
    m = 0
    for t in T:
        m |= t
    return m


def colourings(g,T,selected=0,blocked=0):
    options = None
    for t in T:
        if t & selected:
            continue
        q = t & ~blocked
        if not q:
            return
        if options is None or q.bit_count() < options.bit_count():
            options = q
    if options is None:
        yield selected
    else:
        for i in bits(options):
            yield from colourings(g,T,selected | (1<<i),blocked | g[i])


def zero_partners(g):
    # For every ray i, intersect selections where i is zero.
    C = list(colourings(g,bases(g)))
    bound = 0
    for i in range(len(g)):
        common = (1<<len(g))-1
        for c in C:
            if not (c>>i)&1:
                common &= c
        bound = max(bound,common.bit_count())
    assert bound <= 2
    return bound


class Search:
    def __init__(self,S):
        self.n = len(S)
        self.rays = []
        self.lookup = {}
        for v in S:
            self.add(v)
        assert len(self.rays) == self.n == 20
        self.g = [sum(1<<j for j,y in enumerate(S) if perpendicular(x,y))
                  for x in S]
        self.initial = {self.label(i,j) for i,j in combinations(range(self.n),2)}
        self.initial -= set(range(self.n))
        self.oldopen = {self.label(i,j) for i,j in combinations(range(self.n),2)
                        if self.g[i]>>j&1} - set(range(self.n))
        self.counts = Counter()

    def add(self,r):
        i = self.lookup.get(r)
        if i is None:
            i = self.lookup[r] = len(self.rays)
            self.rays.append(r)
        return i

    @lru_cache(None)
    def normal(self,i,j):
        return self.add(cross(self.rays[i],self.rays[j]))

    def label(self,i,j):
        return self.normal(i,j) if i<j else self.normal(j,i)

    @lru_cache(None)
    def old_contacts(self,x):
        return sum(1<<i for i in range(self.n)
                   if perpendicular(self.rays[x],self.rays[i]))

    @lru_cache(200000)
    def linked(self,x,y):
        return perpendicular(self.rays[x],self.rays[y])

    def graph(self,P):
        g = self.g.copy()
        for i,x in enumerate(P):
            neighbours = self.old_contacts(x)
            for j,y in enumerate(P[:i]):
                if self.linked(x,y):
                    neighbours |= 1<<(self.n+j)
            for j in bits(neighbours):
                g[j] |= 1<<len(g)
            g.append(neighbours)
        return g

    def test(self,P):
        self.counts['final',len(P)] += 1
        g = self.graph(P)
        deg = [x.bit_count() for x in g[self.n:]]
        if min(deg) < 2 or deg.count(2) > 1:
            return
        T = bases(g)
        if covered(T)>>self.n != (1<<len(P))-1:
            return
        self.counts['tested',len(P)] += 1
        common = (1<<len(g))-1
        for c in colourings(g,T):
            common &= c
            if not common:
                return
        raise AssertionError((P,common))

    def last_ray(self,P):
        g = self.graph(P)
        labels = list(range(self.n))+P
        missing = ((1<<len(P))-1) & ~(covered(bases(g))>>self.n)
        if missing:
            # One still uncovered vertex must gain a triangle through the last ray.
            i = next(bits(missing))
            Q = {self.label(P[i],labels[j]) for j in bits(g[self.n+i])}
        else:
            Q = self.oldopen.copy()
            for i,x in enumerate(P):
                Q.update(self.label(x,labels[j]) for j in bits(g[self.n+i]))
        for w in Q:
            if w >= self.n and w not in P:
                self.test(P+[w])

    def bowties(self):
        # If i is prescribed zero, count the old vertices j forced to one.
        C = list(colourings(self.g,bases(self.g)))
        for i in range(self.n):
            left = [c for c in C if not c>>i&1]
            J = [j for j in range(self.n) if all(c>>j&1 for c in left)]
            assert len(J) <= 1
            if not J:
                continue
            allowed = set(range(self.n))-{i,J[0]}
            events = [sum(1<<p for p,c in enumerate(left) if c>>x&c>>y&1)
                      for x,y in combinations(allowed,2)]
            assert all((u|v).bit_count()<len(left) for u in events for v in events)
            print('prescription',i,'forces',J[0],'in',len(left),
                  'colourings, two events cover at most',
                  max((u|v).bit_count() for u in events for v in events))

    def last_two(self,P):
        # P are the first three additions. Q maps each available completion
        # of an earlier edge to the vertices of P that it covers.
        g = self.graph(P)
        labels = [*range(self.n),*P]
        missing = ((1<<len(P))-1) & ~(covered(bases(g))>>self.n)
        Q = {x:0 for x in self.oldopen if x not in P}
        for i,x in enumerate(P):
            for j in bits(g[self.n+i]):
                q = self.label(x,labels[j])
                if q>=self.n and q not in P:
                    Q[q] = Q.get(q,0) | (1<<i)

        # Both new rays are completions of earlier edges.
        for q,r in combinations(Q,2):
            need = missing & ~(Q[q]|Q[r])
            if need:
                if need.bit_count()>1:
                    continue
                t = P[next(bits(need))]
                if not (self.linked(q,t) and self.linked(r,t) and self.linked(q,r)):
                    continue
            self.test(P+[q,r])

        # Only q is such a completion. A base through r must contain q.
        for q in Q:
            need = missing & ~Q[q]
            if need.bit_count()>1:
                continue
            for t in ([P[next(bits(need))]] if need else labels):
                if not self.linked(t,q):
                    continue
                r = self.label(t,q)
                if r>=self.n and r not in P and r not in Q:
                    self.test(P+[q,r])

        # Neither is a completion. They share a base with t. At least one,
        # say q, has a third neighbour a among the earlier rays.
        if missing.bit_count()>1:
            return
        for t in ([P[next(bits(missing))]] if missing else labels):
            for a in labels:
                if a == t:
                    continue
                q = self.label(t,a)
                if q<self.n or q in P or q in Q:
                    continue
                r = self.label(t,q)
                if r>=self.n and r not in P and r not in Q:
                    self.test(P+[q,r])

    def visit(self,P,sets):
        self.counts['prefix',len(P)] += 1
        self.last_ray(P)
        if len(P) == 2:
            self.counts['partners',zero_partners(self.graph(P))] += 1
        if len(P) == 3:
            self.last_two(P)
            return
        if not P:
            Y = self.initial
        else:
            x = P[-1]
            Y = sets[-1]-{x}
            for y in [*range(self.n),*P[:-1]]:
                a = self.label(x,y)
                if a >= self.n and a not in P:
                    Y.add(a)
        for y in sorted(Y):
            # In a prefix choose the least currently available member first.
            if any(y<x and y in L for x,L in zip(P,sets)):
                continue
            self.visit(P+[y],sets+[Y])

    def run(self):
        self.bowties()
        print('pair bounds',zero_partners(self.g),
              max(zero_partners(self.graph([x])) for x in self.initial),flush=True)
        self.visit([],[])
        print('pair bounds after two additions',
              [self.counts['partners',i] for i in range(3)])
        for m in range(1,6):
            print(m,self.counts['prefix',min(3,m-1)],self.counts['final',m],
                  self.counts['tested',m],flush=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    assert all(mul(u,v) == tuple(ex.multiply(u,v)) for u in E for v in E)
    first = [canonical([tuple(x) for x in r])
             for r in json.loads(ex.SOURCE.read_text())['rays']]
    second = [canonical([(x,0,0,0) for x in r]) for r in R[:20]]
    for S in (first,second):
        Search(S).run()
        Search.normal.cache_clear()
        Search.old_contacts.cache_clear()
        Search.linked.cache_clear()


if __name__ == '__main__':
    main()
