"""Exact interval certificates for the two configurations in 056ao.

A real ray uses a nonzero vector, with arbitrary nonzero rescaling.
The displayed positions need one or two scalar roots, bracketed by signs.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


class I:
    def __init__(self,a,b=None):
        self.lo=Q(a)
        self.hi=Q(b if b is not None else a)
        assert self.lo<=self.hi

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __add__(self,t):
        t=box(t)
        return I(self.lo+t.lo,self.hi+t.hi)

    __radd__=__add__

    def __sub__(self,t):
        return self+-box(t)

    def __rsub__(self,t):
        return box(t)+-self

    def __mul__(self,t):
        t=box(t)
        vals=[x*y for x in (self.lo,self.hi) for y in (t.lo,t.hi)]
        return I(min(vals),max(vals))

    __rmul__=__mul__

    def __truediv__(self,t):
        t=box(t)
        assert t.lo*t.hi>0
        return self*I(1/t.hi,1/t.lo)

    def sqrt(self):
        scale=1<<90

        def low(x):
            return isqrt(x.numerator*scale*scale//x.denominator)

        return I(Q(low(self.lo),scale),Q(low(self.hi)+1,scale))

    def nonzero(self):
        return self.lo>0 or self.hi<0


def box(t):
    return t if isinstance(t,I) else I(t)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


X=(I(0),I(0),I(1))


def bar(a):
    return cross(a,cross(X,a))


def grid(w,kind):
    h=w
    if kind==2:
        v=h*h
        u=1+v
        a=6*v-v*v-1
        b=(1-v)*u*u-2*v
        assert a.lo>0
        t=(b+(b*b+a*u*u*u*u).sqrt())/a
        r=t.sqrt()
        s=r
    elif kind==1:
        h=I('0.95')
        r=s=w
    else:
        r=I("1.255")
        s=I("1.24")
    E,F=(I(1),h,r),(I(1),-h,s)
    A,B=cross(bar(E),F),cross(bar(E),bar(F))
    C,D=cross(E,bar(F)),cross(E,F)
    f=cross(bar(A),bar(B))
    g=cross(bar(C),bar(B))
    f1,g1=cross(f,bar(D)),cross(g,bar(D))
    f2,g2=cross(f,f1),cross(g,g1)
    return [A,B,C,D,E,F],[f,f1,f2],[g,g1,g2]


def positions(w,kind,t):
    L,f,g=grid(w,kind)
    A,B,C,D,E,F=L
    if kind==2:
        U=bar(D)
        middle=[cross(U,bar(A)),cross(U,bar(C)),U]
    else:
        m=tuple(a+t*b for a,b in zip(cross(A,X),A))
        n=cross(bar(C),m)
        middle=[m,n,cross(m,n)]
    return f+middle+g+L+[bar(a) for a in L]+[cross(X,a) for a in L]+[X]


def certify_roots(w,kind,t):
    def f(u):
        _,a,b=grid(I(u),kind)
        return dot(a[2],b[2])

    def g(u):
        V=positions(w,kind,I(u))
        return dot(V[5],V[12])

    assert (f(w.lo)*f(w.hi)).hi<0
    if kind!=2:
        assert (g(t.lo)*g(t.hi)).hi<0


bases=[(i,i+1,i+2) for i in (0,3,6)]
bases+=[(i,i+6,i+12) for i in range(9,15)]
contacts=[(2,8),(5,12),(11,13),(12,13),(9,14),(12,14),
          (0,15),(3,15),(0,16),(6,16),(4,17),(6,17),
          (1,18),(7,18),(9,19),(10,19),(10,20),(11,20)]
contacts+=[(i,27) for i in range(21,27)]


def verify(w,kind,t=I(0)):
    # kind counts the shared positions. At kind 1 we vary r,
    # and otherwise h, in the interval w.
    certify_roots(w,kind,t)
    V=positions(w,kind,t)
    if kind==2:
        D=V[12]
        c=D[2]*D[2]/dot(D,D)
        k=39190 if w.lo>Q("0.95") else 39310
        assert Q(k,100000)<c.lo<=c.hi<Q(k+1,100000)
    same={24:22} if kind else {}
    if kind==2:
        same[18]=5
    ids=set(range(28))-same.keys()
    rep=lambda i:same.get(i,i)
    T={tuple(sorted(map(rep,b))) for b in bases}
    E={tuple(sorted(map(rep,a))) for a in contacts}
    E.update(e for b in T for e in combinations(b,2))
    for i in range(28):
        assert any(box(a).nonzero() for a in V[i])
        for j in range(i):
            edge=tuple(sorted((rep(i),rep(j)))) in E
            assert box(dot(V[i],V[j])).nonzero()!=edge
            distinct=any(box(a).nonzero() for a in cross(V[i],V[j]))
            assert distinct==(rep(i)!=rep(j))
    assert T=={b for b in combinations(sorted(ids),3)
               if all(e in E for e in combinations(b,2))}
    return ids,T,E


def colourings(T,E,chosen):
    blocked={b for a,b in E if a in chosen}|{a for a,b in E if b in chosen}
    if chosen&blocked:
        return
    todo=[set(t)-blocked for t in T if not chosen.intersection(t)]
    if not todo:
        yield chosen
        return
    for v in min(todo,key=len):
        yield from colourings(T,E,chosen|{v})


def study(case):
    ids,T,E=case
    assert not list(colourings(T,E,{27}))
    good=list(colourings(T,E,set()))
    assert good
    assert not set.intersection(*good)
    assert ids-set.union(*good)=={27}
    for t in T:
        assert next(colourings(T-{t},E,{27}),None)
    extras=E-{e for t in T for e in combinations(t,2)}
    for e in extras:
        assert next(colourings(T,E-{e},{27}),None)
    print(len(ids),len(T),len(E),len(good))


if __name__=="__main__":
    for w in [I("0.972542627","0.972542629"),I("0.917470958","0.917470960")]:
        study(verify(w,2))
    study(verify(I("1.249534189","1.249534191"),1,I("-0.914","-0.913")))
    study(verify(I("0.935060269","0.935060271"),0,I("-0.939","-0.938")))
