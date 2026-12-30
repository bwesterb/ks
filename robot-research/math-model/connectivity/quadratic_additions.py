"""Five additional real rays on the three- and five-terminal examples."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

from five_additions import Search, sub
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'plane-types'))
import coplanar
import five


class Quadratic(Search):
    def __init__(self,d):
        self.d = d
        if d == 5:
            self.D = ((0,1),(-1,1),(1,0))
            g = coplanar.golden()
            frame = (0,1,17,2,4)
        else:
            assert d == 13
            self.D = ((2,1),(8,2),(6,0))
            g = five.graph()
            frame = (0,2,4,6,3)

        # The five initial rays determine all the others by taking
        # successive common perpendiculars, including the last pole.
        values = [(1,0,0),(0,1,0),(0,0,1),(0,1,1),(1,0,1)]
        q = {i:tuple((a,0) for a in x) for i,x in zip(frame,values)}
        while len(q)<len(g):
            u = next(i for i,row in enumerate(g)
                     if i not in q and len(row&q.keys())>=2)
            a,b = sorted(g[u]&q.keys())[:2]
            q[u] = self.norm(q[a],q[b])

        self.rays = []
        self.lookup = {}
        self.n = n = len(g)-1
        for i in range(len(g)):
            assert {j for j in range(len(g)) if self.perp(q[i],q[j])} == g[i]
            if i<n:
                assert self.add(q[i]) == i
        self.g = [sum(1<<j for j in row if j<n) for row in g[:n]]
        self.initial = {self.label(i,j) for i,j in combinations(range(n),2)}
        self.initial -= set(range(n))
        self.oldopen = {self.label(i,j) for i,j in combinations(range(n),2)
                        if self.g[i]>>j&1} - set(range(n))
        self.counts = Counter()

    def mul(self,x,y):
        a,b = x
        c,d = y
        return a*c+self.d*b*d,a*d+b*c

    def weighted(self,x):
        return tuple(self.mul(a,b) for a,b in zip(x,self.D))

    def perp(self,x,y):
        terms = [self.mul(a,b) for a,b in zip(self.weighted(x),y)]
        return all(sum(v)==0 for v in zip(*terms))

    def norm(self,x,y):
        a,b = self.weighted(x),self.weighted(y)
        v = [sub(self.mul(a[i-2],b[i-1]),self.mul(a[i-1],b[i-2]))
             for i in range(3)]
        r,s = next((x,y) for x,y in v if x or y)
        w = [self.mul((r,-s),u) for u in v]
        g = gcd(*(a for z in w for a in z))
        if r*r-self.d*s*s<0:
            g = -g
        return tuple((a//g,b//g) for a,b in w)

    @lru_cache(None)
    def normal(self,i,j):
        return self.add(self.norm(self.rays[i],self.rays[j]))

    @lru_cache(None)
    def old_contacts(self,x):
        return sum(1<<i for i in range(self.n)
                   if self.perp(self.rays[x],self.rays[i]))

    @lru_cache(200000)
    def linked(self,x,y):
        return self.perp(self.rays[x],self.rays[y])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for d in (5,13):
        Q = Quadratic(d)
        print('seed',d,Q.n,len(Q.initial),len(Q.oldopen),flush=True)
        Q.run()
        Quadratic.normal.cache_clear()
        Quadratic.old_contacts.cache_clear()
        Quadratic.linked.cache_clear()
