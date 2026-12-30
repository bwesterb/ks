"""053c. Exact verification of the extremal seven-terminal configuration.

Run without arguments for the algebra and type, with the order-17 log(s)
from 030c for the prior reduction to one list of incidences.
"""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from coplanar import ROOT, seventeen, sixteen, type_counts


def target():
    h = [0]*17
    for i in range(7):
        sixteen.join(h,2*i,2*i+1)
    for t in [(0,2,4),(1,6,8),(3,10,14),(5,14,15),(7,15,16)]:
        for i,j in combinations(t,2):
            sixteen.join(h,i,j)
    for i,j in [(1,12),(8,11),(9,16),(10,13)]:
        sixteen.join(h,i,j)
    return sixteen.augment(h,7)


def reduce_graphs(paths):
    counts, graphs = seventeen.read(paths)
    assert counts == [776579,1477789357,133530797,28323801,16765]
    reps = {}
    for g in graphs:
        if len(g)>=25:
            reps.setdefault(seventeen.relabel(g),g)
    print('At least seven pairs',len(reps))
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        ROOT/'active-extension/filter.cpp','-o',exe],check=True)
        passed = sixteen.survivors(exe,list(reps.values()),34)
    assert passed == [target()]
    print('Unique incidence list verified')


# The irreducible polynomial in increasing powers of X.
P = (-95,-598,-1267,1110,556,26)


def poly(t):
    return sum(a*t**i for i,a in enumerate(P))


def expr(t):
    return (-188851338*t**4 - 3941093958*t**3 - 5811744990*t**2
            + 13908356156*t + 797044574)*F(1,2782473335)


def determinant(a):
    b = [list(map(F,row)) for row in a]
    n = len(b)
    assert all(len(row)==n for row in b)
    d = F(1)
    for i in range(n):
        k = next((k for k in range(i,n) if b[k][i]),None)
        if k is None:
            return 0
        if k!=i:
            b[k],b[i] = b[i],b[k]
            d = -d
        d *= b[i][i]
        for j in range(i+1,n):
            c = b[j][i]/b[i][i]
            for k in range(i,n):
                b[j][k] -= c*b[i][k]
    return d


def equations(X,Y):
    A = (1+X)**3
    B = X*Y+2*X+2
    C = A**2+X*Y*B**2
    u,v,w = -Y*(X+1),1-X**2-X*Y,2*X+Y+2
    return (X*B**2*u + C*v + X*A*B*w,
            A*B*(v-2*u) + (X*Y*B**2-A**2)*w)


def elimination():
    # Test the polynomial identity by interpolation in X (degree <= 60).
    # Multiply the Sylvester matrix by evaluation at Y = 0,...,7.
    for X in range(61):
        mat = [[Y**i*z for z in equations(X,Y) for i in range(4)] for Y in range(8)]
        r = -2*X**13*(X+1)**23*(4*X+1)*poly(X)
        assert determinant(mat)==prod(map(factorial,range(8)))*r
    # Degree 5. Exclude all roots and all monic quadratic divisors mod 29.
    for u in range(29):
        assert poly(u)%29
        for v in range(29):
            a = list(P)
            for i in range(5,1,-1):
                a[i-1] -= u*a[i]
                a[i-2] -= v*a[i]
            assert a[0]%29 or a[1]%29
    t = F(108720,100000)
    assert poly(t)<0<poly(t+F(1,100000))
    assert F(1335,1000)<expr(t)<F(134,100)
    print('Elimination and irreducibility verified')

class K:
    """Rational coefficients modulo P."""
    def __init__(self,val):
        if isinstance(val,K):
            self.c = val.c
            return
        a = list(map(F,val)) if isinstance(val,(tuple,list)) else [F(val)]
        while len(a)>5:
            r = a.pop()/26
            for i,v in enumerate(P[:5]):
                a[len(a)-5+i] -= r*v
        self.c = tuple(a+[F(0)]*(5-len(a)))

    def __add__(self,r):
        return K([a+b for a,b in zip(self.c,K(r).c)])

    __radd__ = __add__

    def __neg__(self):
        return K([-a for a in self.c])

    def __sub__(self,r):
        return self+(-r)

    def __rsub__(self,l):
        return l+(-self)

    def __mul__(self,r):
        a = [0]*9
        b = K(r).c
        for i,x in enumerate(self.c):
            for j,y in enumerate(b):
                a[i+j] += x*y
        return K(a)

    __rmul__ = __mul__

    def __pow__(self,p):
        assert p>=0
        r = K(1)
        for _ in range(p):
            r *= self
        return r

    def __bool__(self):
        return any(self.c)


X = K([0,1])
Y = expr(X)
a,b,c = (1+X+X*Y)*X*Y, -X*(X*Y+2*X+2), 1-X**2+X*Y
D = b*b-4*a*c


class L:
    """s+t sqrt(D) with s,t in K."""
    def __init__(self,s,t=0):
        self.s = K(s)
        self.t = K(t)

    def __add__(self,r):
        return L(self.s+r.s,self.t+r.t)

    def __sub__(self,r):
        return L(self.s-r.s,self.t-r.t)

    def __mul__(self,r):
        return L(self.s*r.s+D*self.t*r.t,self.s*r.t+self.t*r.s)

    def __bool__(self):
        return bool(self.s or self.t)


def field():
    assert not poly(X)
    assert not any(equations(X,Y))
    norm = determinant([(D*X**i).c for i in range(5)])
    assert norm==F(317343859841433600,371293)
    assert norm.denominator==13**5
    print('Quadratic discriminant norm',norm)


def geometry():
    A = (1+X)**3
    B = X*Y+2*X+2
    C = A**2+X*Y*B**2
    d = list(map(L,[1,Y,X*Y]))
    r = {}
    def ray(i,*v):
        r[i] = tuple(L(z) for z in v)

    def cross(u,v):
        a,b = [[s*t for s,t in zip(d,p)] for p in (u,v)]
        return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))

    def dot(u,v):
        p,q,t = [x*y*z for x,y,z in zip(u,v,d)]
        return p+q+t

    ray(0,1,0,0)
    ray(1,0,1,0)
    ray(17,0,0,1)
    ray(24,1,1,0)
    ray(2,0,1,1)
    ray(4,0,-X,1)
    ray(3,1+X,X,-1)
    ray(5,1+X,1,1)
    ray(14,X*Y,-2*X,1-X)
    ray(10,X*(1+X)*Y,1-X**2+X*Y,B)
    ray(15,-(1+X)*Y,1-X**2-X*Y,2*X+Y+2)
    ray(11,-A,-X*(X**2+X*Y+4*X+3),B)
    ray(8,X*Y*B,0,A)
    ray(6,A,0,-B)
    ray(7,X*Y*B**2,C,A*B)
    ray(9,A**2,C,-A*B)
    r[12] = (L(2*a),L(0),L(-b,1))
    r[16] = cross(r[7],r[15])
    r[23] = cross(r[12],r[24])
    r[13] = cross(r[12],r[23])
    for h in range(1,6):
        r[17+h] = cross(r[2*h],r[2*h+1])
    g = target()
    for i,j in combinations(range(25),2):
        assert any(cross(r[i],r[j])), (i,j)
        assert bool(dot(r[i],r[j])) != seventeen.adjacent(g,i,j), (i,j)
    print('Exact graph verified over degree ten')

def graph_type():
    g = target()
    vertices = range(25)
    adj = [{j for j in vertices if seventeen.adjacent(g,i,j)} for i in vertices]
    c = [int(i>=17)+int(i==24) for i in vertices]
    for _ in range(3):
        t = [(c[i],tuple(sorted(c[j] for j in adj[i]))) for i in vertices]
        c = [t.index(v) for v in t]
    assert len(set(c))==25
    counts = type_counts([v-{24} for v in adj[:24]],list(range(17,24)))
    assert '0000000' not in counts and sum(s.count('1')==1 for s in counts)==7
    assert (len(counts),sum(counts.values()))==(92,147)
    for i,j in combinations(range(7),2):
        assert len({(word[i],word[j]) for word in counts})==4
    print(len(counts),'types and',sum(counts.values()),'colourings')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    elimination()
    field()
    geometry()
    graph_type()
    if len(sys.argv)>1:
        reduce_graphs(sys.argv[1:])
