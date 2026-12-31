"""Verify the small real boundary types. All arithmetic is exact."""
from itertools import combinations
from boundary import boundary, triangles, bad11, clifton, implies


def integer_graph(v):
    assert all(any(x) for x in v)
    assert all(any(x[i]*y[j]!=x[j]*y[i] for i,j in combinations(range(3),2))
               for x,y in combinations(v,2))
    return [sum(1<<j for j,y in enumerate(v) if not sum(a*b for a,b in zip(x,y)))
            for x in v]


SMALL_OR=[(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,-1,1),(1,0,1),
          (1,1,-1),(-1,2,1),(1,0,-3),(3,1,1),(3,-10,1),
          (-1,-3,0),(-3,1,-1),(3,-1,-10)]


def integers():
    X,Y,Z=(1,0,0),(0,1,0),(0,0,1)
    g=integer_graph([X,Y,Z,(0,1,1),(1,0,1),(1,2,0)])
    yield g,(3,4,5),7,1
    g=integer_graph([X,Y,Z,(0,1,1),(1,0,1)])
    yield g,(3,4,2),3,1
    g=integer_graph([X,Y,Z,(1,1,-1),(1,0,1),(-1,2,1),(0,1,1)])
    yield g,(6,2,5),1,2
    g=integer_graph(SMALL_OR)
    yield g,(0,10,13),0,5


def extra_base():
    # 19 t^2 = 99 t+1. Coefficients below are affine functions of t.
    # Multiply the third new ray through by 19.
    v=[[(a,0) for a in x] for x in SMALL_OR]+[
       [(0,0),(1,0),(0,1)],
       [(-1,-10),(0,-3),(3,0)],
       [(60,297),(-10,-1009),(19,190)]]

    def mul(x,y):
        a,b=x
        c,d=y
        return 19*a*c+b*d,19*(a*d+b*c)+99*b*d

    def dot(u,v):
        return tuple(sum(q) for q in zip(*(mul(x,y) for x,y in zip(u,v))))

    assert all(any(dot(x,x)) for x in v)
    assert all(any(mul(x[i],y[j])!=mul(x[j],y[i])
                   for i,j in combinations(range(3),2)) for x,y in combinations(v,2))
    return [sum(1<<j for j,y in enumerate(v) if not any(dot(x,y))) for x in v]


def clifton_extensions():
    A,B=(1,1,1),(-1,1,1)
    E,F,D=(0,-1,1),(2,1,1),(-2,1,1)
    c,d=(0,1,0),(0,0,1)
    u,v,w,q=(-1,0,1),(1,-1,0),(-1,0,-1),(1,1,0)
    assert integer_graph([A,B,c,d,q,w,v,u])==clifton
    assert boundary(clifton,(0,1))=={0,1,2}
    assert integer_graph([F,A,w,q,d,c,v,u,E,B])==implies
    assert boundary(implies,(1,0))=={0,2,3}
    for V,(graph,terminals) in zip([[(1,-2,1),F,w,q,v,c,d,E,A,u,B],
                                    [F,D,w,q,v,u,d,c,A,B,E]],bad11):
        assert integer_graph(V)==graph
        t=boundary(graph,terminals)
        assert not 0 in t and {1,2,4}<=t
        print('Non-basis triple',terminals,sorted(t))


def product(a,b):
    # Polynomials in r, using r^3=2r^2-r+1.
    v=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    for i in (4,3):
        v[i-3]+=v[i]
        v[i-2]-=v[i]
        v[i-1]+=2*v[i]
    return v[:3]


def cubic():
    def dot(u,v):
        return [sum(q) for q in zip(*(product(x,y) for x,y in zip(u,v)))]

    z,o,r,s,p,m=[0],[1],[0,1],[0,0,1],[1,0,1],[0,-1]
    A=[(o,z,z),(z,o,z),(z,z,o)]
    for v,w in [((z,o,r),(z,m,o)),((p,s,m),(r,m,o))]:
        for _ in range(3):
            A.extend([v,w])
            v,w=(v[2],*v[:2]),(w[2],*w[:2])
    assert all(any(dot(v,v)) for v in A)
    assert all(any(product(x[i],y[j])!=product(x[j],y[i])
                   for i,j in combinations(range(3),2)) for x,y in combinations(A,2))
    return [sum(1<<j for j,y in enumerate(A) if not any(dot(x,y))) for x in A]


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for g,B,missing,cost in integers():
        assert len(triangles(g))==cost
        t=boundary(g,B)
        print('Single exclusion',B,len(g),cost,sorted(t))
        assert t==set(range(8))-{missing}
    g=cubic()
    assert len(triangles(g))==8 and boundary(g,(3,5,7))==set(range(1,7))
    print('Not all equal on',len(g),'rays with',len(triangles(g)),'bases')
    g=extra_base()
    assert len(triangles(g))==6 and boundary(g,(0,10,13))==set(range(1,7))
    print('Not all equal on',len(g),'rays with',len(triangles(g)),'bases')
    clifton_extensions()
