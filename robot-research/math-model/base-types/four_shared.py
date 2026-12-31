"""056bp44. Check all four examples and test for a seventh disjoint basis."""
from itertools import combinations
from math import gcd


def red(x):
    d=gcd(*x)
    assert d
    if next(j for j in x if j)<0:
        d=-d
    return tuple(i//d for i in x)


def dot(a,b):
    return sum(x*y*z for x,y,z in zip(a,b,W))


def normal(a,b):
    # Cross product of Wa and Wb for the positive diagonal metric W.
    v=red(tuple(W[i-2]*W[i-1]*(a[i-2]*b[i-1]-a[i-1]*b[i-2])
                for i in range(3)))
    assert not dot(a,v) and not dot(b,v)
    return v


X=(0,0,1)
A=(X,(1,0,0),(0,1,0))


def contact(u,v):
    return not set(u)&set(v) and any(not dot(a,b) for a in u for b in v)


def setup(i):
    global W
    W=((2,2,1),(1,1,1),(1,1,1),(2,1,2))[i]
    b=(1,(3,2,1,1)[i],0)
    B=(X,b,normal(b,X))
    P=[(0,1,1),(1,0,-1),(0,1+(i==3),-1),(1,0,1)]
    C=[]
    for j,p in enumerate(P):
        q=normal(p,B[1+j%2])
        r=normal(p,q)
        C.append((p,q,r))
    return A,B,C


def possible(C,V):
    # Two hits at the same oblique slot.
    for t,u in combinations(C,2):
        for a in t:
            for b in u:
                v=normal(a,b)
                if v in V or not dot(v,X):
                    continue
                h=normal(v,X)
                w=normal(v,h)
                yield tuple(sorted([h,v,w]))
    # A horizontal hit and an oblique hit.
    for t in C:
        for a in t:
            h=normal(X,a)
            if h in V:
                continue
            for u in C:
                for b in u:
                    v=normal(h,b)
                    w=normal(v,h)
                    yield tuple(sorted([h,v,w]))


def orthogonal(t):
    return all(not dot(a,b) for a,b in combinations(t,2))


for i in range(4):
    A,B,C=setup(i)
    V={x for row in [A,B]+C for x in row}
    assert len(V)==17
    assert all(red(x)==x for x in V)
    assert all(orthogonal(row) for row in [A,B]+C)
    assert all(contact(u,v) or (u,v)==(A,B) for u,v in combinations([A,B]+C,2))
    assert all(dot(x,X) for t in C for x in t)
    triangles=sum(map(orthogonal,combinations(V,3)))
    hits=max(sum(not dot(normal(X,y),z) for row in C for z in row)
             for t in C for y in t)
    assert hits==2
    candidates=[q for q in set(possible(C,V)) if not set(q)&V]
    assert all(orthogonal(q) and contact(q,A) and contact(q,B) for q in candidates)
    full=[q for q in candidates if all(contact(q,t) for t in C)]
    print(i+1,triangles,hits,len(candidates),len(full))
    assert not full
