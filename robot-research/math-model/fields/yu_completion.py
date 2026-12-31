"""Generate the Yu-Oh supported outside frames for yu_completion.cpp.

Run from any directory. The output is the input stream of the C++ checker.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path


def dot(x,y):
    return sum(i*j for i,j in zip(x,y))


def cross(x,y):
    return tuple(x[j-2]*y[j-1]-x[j-1]*y[j-2] for j in range(3))


def add(x,y):
    return tuple(i+j for i,j in zip(x,y))


def scale(a,x):
    return tuple(a*i for i in x)


def norm(x):
    r=gcd(*x)*(1 if next(u for u in x if u)>0 else -1)
    return tuple(u//r for u in x)


def perp(x,y):
    return norm(cross(x,y))


def rational(x):
    return x,(0,0,0)


def field_norm(d,x):
    # Represent a ray by u + sqrt(d) v. Make its first nonzero
    # coefficient rational by multiplying by the conjugate.
    u,v=x
    k=next(i for i in range(3) if u[i] or v[i])
    a=add(scale(u[k],u),scale(-d*v[k],v))
    b=add(scale(u[k],v),scale(-v[k],u))
    t=gcd(*a,*b)*(1 if a[k]>0 else -1)
    return tuple(i//t for i in a),tuple(i//t for i in b)


def field_cross(d,x,y):
    (a,b),(c,e)=x,y
    u=add(cross(a,c),scale(d,cross(b,e)))
    v=add(cross(a,e),cross(b,c))
    return field_norm(d,(u,v))


def roots(p,q,r):
    a=perp(p,q)
    b=perp(p,a)

    def test(x):
        return dot(x,q)*dot(x,r)-dot(x,x)*dot(q,r)

    A=test(a)
    C=test(b)
    B=test(add(a,b))-A-C
    assert A
    D=B*B-4*A*C
    if D<0:
        return
    m=isqrt(D)
    u=add(scale(2*A,b),scale(-B,a))
    if m*m==D:
        for t in {m,-m}:
            x=norm(add(u,scale(t,a)))
            y=perp(x,q)
            z=perp(x,y)
            assert not dot(z,r)
            if not {x,y,z}&P:
                yield 1, (rational(x),rational(y),rational(z))
    else:
        while D%(m*m):
            m-=1
        d=D//(m*m)
        for t in (m,-m):
            x=field_norm(d,(u,scale(t,a)))
            y=field_cross(d,x,rational(q))
            z=field_cross(d,x,y)
            assert not dot(z[0],r) and not dot(z[1],r)
            assert all(any(v) for _,v in (x,y,z))
            yield d, (x,y,z)


coordinates=Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
V=[tuple(map(int,t.split()[::2])) for t in coordinates.read_text().splitlines()[1:]]
assert len(set(V))==31 and all(norm(x)==x for x in V)
P={v for v in V if max(map(abs,v))==1}
assert len(P)==13
frames=defaultdict(set)
for t in combinations(sorted(P),3):
    if all(dot(x,y) for x,y in combinations(t,2)):
        for d,T in roots(*t):
            frames[d].add(tuple(sorted(T)))


# All twelve possible doubly supported outsiders close an old edge.
C={perp(x,y) for x,y in combinations(P,2)}-P
assert len(C)==12
for x in C:
    a,b=[p for p in P if not dot(x,p)]
    assert not dot(a,b)
assert all(dot(x,y) for x,y in combinations(C,2))
assert all(any(not dot(x,p) for p in P) for x in set(V)-P)
assert set(frames)=={1,5}
assert [len(frames[d]) for d in [1,5]]==[4,8]
assert len({u for f in frames.values() for T in f for u in T})==36
print(*[len(frames[d]) for d in [1,5]])
for u in sorted(P):
    print(*u)
for d in [1,5]:
    for T in sorted(frames[d]):
        for u,v in T:
            print(*u,*v)


def orbit(W):
    for signs in product([-1,1],repeat=3):
        for order in permutations(range(3)):
            def image(x):
                return norm(tuple(s*x[i] for s,i in zip(signs,order)))
            yield tuple(sorted(map(image,W)))


A=set(orbit(set(V)-P))
assert len(A)==6
print(len(A))
for t in sorted(A):
    for x in t:
        print(*x)
