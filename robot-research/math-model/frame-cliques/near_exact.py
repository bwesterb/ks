"""Rigidity, exact coordinates and candidate frames for 057h.

First run orders.py as in 057f. Pipe in its two signed survivors and
pass the case number (1 or 2) as an argument. Pipe the output of this
script to seven_area.cpp. Run with assertions enabled.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from collections import Counter
import sys
import orders


CASE = int(sys.argv[1])
assert CASE in (1,2)
D,J = (4,1) if CASE==1 else (3,2)   # a^D+a^J=1


def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**j*t*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,t in enumerate(A[0]) if t)


@lru_cache(None)
def bracket(bits):
    h = 2**bits
    lo,hi = 0,h
    while hi-lo>1:
        m = (lo+hi)//2
        if m**D+m**J*h**(D-J) < h**D:
            lo=m
        else:
            hi=m
    return tuple(lo**i*h**(D-1-i) for i in range(D)), tuple(
        hi**i*h**(D-1-i) for i in range(D))


class K:
    """A polynomial in a of degree < D with a positive integer denominator."""
    __slots__ = ("v","d")

    def __init__(self, v, d=1):
        if isinstance(v,int):
            v = (v,)+(0,)*(D-1)
        assert len(v)==D and d
        g = gcd(*v,d)*(1 if d>0 else -1)
        self.v = tuple(t//g for t in v)
        self.d = d//g

    def __hash__(x):
        return hash((x.v,x.d))

    def __eq__(x,y):
        return isinstance(y,K) and x.v==y.v and x.d==y.d

    def __bool__(x):
        return any(x.v)

    def __neg__(x):
        return K([-t for t in x.v], x.d)

    def __add__(x,y):
        if isinstance(y,int):
            y=K(y)
        return K([a*y.d+b*x.d for a,b in zip(x.v,y.v)], x.d*y.d)

    __radd__=__add__

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return (-x)+y

    def __mul__(x,y):
        if isinstance(y,int):
            return K([t*y for t in x.v],x.d)
        v = [0]*(2*D-1)
        for i,t in enumerate(x.v):
            for j,u in enumerate(y.v):
                v[i+j]+=t*u
        for i in reversed(range(D,2*D-1)):
            v[i-D]+=v[i]
            v[i-D+J]-=v[i]
        return K(v[:D],x.d*y.d)

    __rmul__=__mul__

    def __truediv__(x,y):
        return x*(K(y) if isinstance(y,int) else y).inv()

    def __rtruediv__(x,y):
        return x.inv()*y

    def __pow__(x,n):
        if n<0:
            return x.inv()**(-n)
        return prod([x]*n,start=K(1))

    @lru_cache(None)
    def inv(x):
        # Cramer's rule, solving the multiplication matrix times v = e_0.
        cols = [K(x.v)*K(tuple(int(i==j) for i in range(D))) for j in range(D)]
        A = [[t.v[i] for t in cols] for i in range(D)]
        assert all(t.d==1 for t in cols)
        ans = K([(-1)**j*x.d*det([r[:j]+r[j+1:] for r in A[1:]])
                 for j in range(D)], det(A))
        assert x*ans == K(1)
        return ans

    def sign(x):
        if not x:
            return 0
        for bits in (64,128,256,512):
            lo,hi = bracket(bits)
            if sum(t*(l if t>=0 else h) for t,l,h in zip(x.v,lo,hi))>0:
                return 1
            if sum(t*(h if t>=0 else l) for t,l,h in zip(x.v,lo,hi))<0:
                return -1
        raise ArithmeticError("Refine the isolating interval")


def force():
    lines=[line.split() for line in sys.stdin if line.strip()]
    assert len(lines)==2
    slot,*M=lines[CASE-1]
    expected=["-001102", "0-11222", "01-2210", "012-120", "0112-22",
              "01212-.", "01110.-" if CASE==1 else "01120.-"]
    assert slot=="".join(expected)
    d,E,L=orders.constraints(slot,list(map(int,M)))
    Q=orders.propagate(d,E,L,True)
    assert Q and len(Q)==89 and len(Q[0])==6+CASE

    def relation(**terms):
        return all(not sum(c*Q[int(i[1:])][t] for i,c in terms.items())
                   for t in range(len(Q[0])))

    known={0,1,2,3}
    if CASE==1:
        assert relation(w9=1,w8=-4)
        assert relation(w0=1,w2=1,w8=-4)
        assert relation(w18=1,w1=-2,w0=2)
        assert relation(w19=1,w8=-2,w0=1)
        known.add(8)
    else:
        assert relation(w60=1,w45=-2)
        assert relation(w61=1,w45=-3)
        assert relation(w1=1,w0=-2,w2=-1,w3=-1,w45=-5)
        assert relation(w64=1,w0=-1,w2=-1)
        assert relation(w65=1,w64=-1,w45=-6)
        known.add(45)

    # Given the indicated rows, force the first 12 complementary pairs.
    basis = {}

    def reduce_row(row):
        for k,r in sorted(basis.items()):
            if row[k]:
                row=[r[k]*x-row[k]*y for x,y in zip(row,r)]
        return row

    def add_row(row):
        row=reduce_row(row)
        if any(row):
            basis[next(i for i,v in enumerate(row) if v)]=row

    for k in sorted(known):
        add_row(Q[k])
    for i in range(0,24,2):
        assert not any(reduce_row([x-y for x,y in zip(Q[i],Q[i+1])]))
        add_row(Q[i])
        add_row(Q[i+1])
    return expected


def parameters():
    # S,T,c,d,e,f,g, in the coordinates of the note.
    if CASE==1:
        return [K(v) for v in [(-1,1,1,2), (1,0,-1,0), (-1,0,-1,-1),
                               (1,0,0,-1), (0,1,-2,0), (0,1,-1,-1), (0,-1,2,0)]]
    return [K(v,11) for v in [(31,43,18), (-9,1,15), (-3,4,5), (7,-2,3),
                              (-8,-15,-5), (1,-5,2)]] + [K((13,17,10))]


S,T,c,d,e,f,g = parameters()
assert S.sign()==T.sign()==1
metric = (S,T,K(1))


def dot(x,y):
    return sum(a*b*t for a,b,t in zip(x,y,metric))


def ray(x):
    first=next(v for v in x if v)
    return tuple(v/first for v in x)


def cross(x,y):
    a,b,c=x
    p,q,r=y
    return ray(((b*r-c*q)/S,(c*p-a*r)/T,a*q-b*p))


def geometry():
    zero,one=K(0),K(1)
    A=((one,zero,zero),(zero,one,zero),(zero,zero,one))
    b0,b1=ray((zero,one,T)),ray((one,-one,one))
    b2=cross(b0,b1)
    frames=[A,(b0,b1,b2)]
    for v,w in [((zero,one,c),b1),((one,zero,d),b1),((one,zero,e),b2),
                ((zero,one,f),b2),((one,g,zero),b2)]:
        u=ray(v)
        z=cross(u,w)
        frames.append((u,z,cross(u,z)))
    return frames


frames=geometry()
old=[r for frame in frames for r in frame]


def contacts(f, g):
    if not set(f).isdisjoint(g):
        return []
    p = [(i,j) for i in range(3) for j in range(3) if not dot(f[i],g[j])]
    assert len(p) <= 1
    return p


def check(pattern):
    assert len(set(old)) == 21
    assert all(not dot(x,y) for f in frames for x,y in combinations(f,2))
    assert sum(all(not dot(x,y) for x,y in combinations(f,2))
               for f in combinations(old,3)) == 7
    for i,j in combinations(range(7),2):
        p = contacts(frames[i],frames[j])
        if (i,j) == (5,6):
            assert not p
        else:
            assert p == [(int(pattern[i][j]), int(pattern[j][i]))]


def additional_frames():
    poles = {cross(x,y) for x,y in combinations(old,2)}
    assert len(poles) == 104
    # Frames without two informative slots have at most three contacts.
    for p in poles:
        touched = [i for i,f in enumerate(frames)
                   if p not in f and any(not dot(p,y) for y in f)]
        assert len(touched) <= 3
    seen = set(map(frozenset, frames))
    for p in poles:
        for q in old:
            if p == q:
                continue
            r = cross(p,q)
            f = (p,r,cross(p,r))
            key = frozenset(f)
            if key in seen:
                continue
            seen.add(key)
            assert len(key) == 3 and all(not dot(x,y) for x,y in combinations(f,2))
            if sum(len(contacts(g,f)) for g in frames) >= 4:
                yield f


def approximate(x):
    """Truncate the true unit vector at scale 10^7, coordinate by coordinate."""
    size = 10**7
    s = dot(x,x)
    ans = []
    for c,w in zip(x,metric):
        z = c*c*w/s * (size*size)
        l,h = 0,size+1
        while h > l+1:
            m = (l+h)//2
            if (z-m*m).sign() < 0:
                h = m
            else:
                l = m
        assert (z-l*l).sign() >= 0 and (z-h*h).sign() < 0
        ans.append(c.sign()*l)
    return ans


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check(force())
    extra = list(additional_frames())
    counts = Counter(sum(len(contacts(g,f)) for g in frames) for f in extra)
    assert counts == ({4:39, 5:1} if CASE==1 else {4:49, 5:3}), counts
    print(len(extra))
    for f in frames+extra:
        for x in f:
            print(*approximate(x))
        for g in frames:
            c = contacts(g,f)
            print(*c[0] if c else (-1,-1))


if __name__ == "__main__":
    main()
