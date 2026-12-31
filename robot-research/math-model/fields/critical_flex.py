"""049zzl. A flexible critical failure of proper three-colouring at 18."""
from itertools import combinations
from sympy import Poly, QQ, Rational, expand, symbols

x,y,z=symbols('x y z')
V=[
    (0,1,0), (1,0,1), (-y,-x,x*y), (-y,1,x*y),
    (0,0,-1), (1,x,0), (1,-1,0), (x-1,0,x),
    ((x-1)*(y*z*z+1),-x*(z+1),x*y*z*(z+1)),
    (1,0,0), (0,1,1), (0,z,1),
    (1,0,-x), (y,x,y), (-y,1,-y), (-1,0,x-1),
    (1-x,x,-x), (-y*(z+1),1-x,y*z*(x-1)),
]
steps=[
    (2,1,10), (4,0,9), (12,0,1), (6,2,4), (14,10,12),
    (5,4,14), (13,6,12), (3,1,5), (16,3,13), (15,0,16),
    (17,11,16), (7,0,15), (8,11,17),
]
edges={(0,9),(9,10),(9,11),(0,1)}
for i,j,k in steps:
    edges.add(tuple(sorted((i,j))))
    edges.add(tuple(sorted((i,k))))
assert len(edges)==30
closing={
    (13,14):-y*(x*y-x+y),
    (7,8):x*((x-1)**2+y*(x*x-x+1)*z*z+x*y*z),
}


def dot(a,b):
    return x*a[0]*b[0]+y*a[1]*b[1]+a[2]*b[2]


def colour(g,rest,A=0,B=0,C=0):
    if not rest:return True
    t=rest&-rest
    h=g[t.bit_length()-1]
    if not h&A and colour(g,rest^t,A|t,B,C):return True
    if A and not h&B and colour(g,rest^t,A,B|t,C):return True
    return bool(B and not h&C and colour(g,rest^t,A,B,C|t))


def check():
    f=Poly(84*z*z+80*z+9,z,domain=QQ)
    assert f.is_irreducible and f.discriminant()>0

    def zero(h):
        p=expand(h).subs({x:Rational(4,5),y:Rational(4,9)})
        return Poly(p,z,domain=QQ).rem(f).is_zero

    g=[0]*18
    for i,j in combinations(range(18),2):
        a,b=V[i],V[j]
        h=expand(dot(a,b))
        if (i,j) in edges:assert h==0
        if (i,j) in closing:assert expand(h-closing[i,j])==0
        assert zero(h)==((i,j) in edges or (i,j) in closing)
        assert any(not zero(a[k-1]*b[k]-a[k]*b[k-1]) for k in range(3))
        if zero(h):
            g[i]|=1<<j
            g[j]|=1<<i
    M=(1<<18)-1
    assert not colour(g,M)
    for i,j in edges|set(closing):
        t=g.copy()
        t[i]^=1<<j
        t[j]^=1<<i
        assert colour(t,M)
    for i in range(18):assert colour(g,M^(1<<i))
    print("verified",g)


if __name__=="__main__":
    check()
