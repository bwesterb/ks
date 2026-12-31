"""057zzbk. All placements of the five-terminal incidence pattern."""
from collections import Counter
from itertools import combinations
from binary_pair import cross, product
from singleton_obstructions import colours

# Basis labels follow the note. For six terminals split 15 into 15,16.
B = [(i,5+2*i,6+2*i) for i in range(5)]
B += [(5,7,10),(6,11,14),(8,12,15),(9,13,15)]
six = B[:-1]+[(9,13,16),(15,16,17)]


def add(*polys):
    t = Counter()
    for p in polys:
        t.update(p)
    return {i:x for i,x in t.items() if x}


def neg(p):
    return {i:-x for i,x in p.items()}


def dot(v,w):
    return add(*(product(p,q) for p,q in zip(v,w)))


def divide(p,f):
    """Exact division by a monic polynomial, or None."""
    a,b = max(f)
    assert f[a,b]==1 and a+b>0
    q = {}
    while p:
        i,j = max(p)
        if i<a or j<b:
            return None
        h = p[i,j]
        q[i-a,j-b] = h
        p = add(p,product({(i-a,j-b):-h},f))
    return q


zero,one,r,u = {},{(0,0):1},{(1,0):1},{(0,1):1}
R,U,t = product(r,r),product(u,u),product(r,u)
D = add(R,neg(U))
S = add(product(D,D),product(R,U))
A,C = add(R,one),add(U,one)
good = (r,u,D,A,C,S,add(S,R),add(S,U),add(S,R,U,one),
        add(product(R,S),product(U,U)),add(product(U,S),product(R,R)),
        add(product(R,R),U),add(product(U,U),R))


def nonzero(p):
    if not p:
        return False
    for f in good:
        while (q:=divide(p,f)) is not None:
            p = q
    return set(p)=={(0,0)}


rD,uD = product(r,D),product(u,D)
v = [
    (neg(product(rD,A)),product(uD,C),neg(product(t,add(S,R,U,one)))),
    (zero,r,neg(one)), (neg(uD),product(r,U),S), (neg(u),zero,one),
    (neg(product(R,u)),neg(rD),neg(S)),
    (neg(product(u,A)),neg(rD),D), (neg(uD),product(r,C),D),
    (zero,one,r), (one,zero,zero), (t,D,zero), (neg(D),t,neg(u)),
    (one,zero,u), (zero,one,zero), (neg(D),t,zero), (t,D,neg(r)),
    (zero,zero,one)
]
extra = {(1,14):product(r,add(D,one)), (3,10):product(u,add(D,neg(one))),
         (2,11):product(u,add(S,neg(D))), (4,7):neg(product(r,add(S,D)))}


def edges(bases):
    return {e for b in bases for e in combinations(b,2)}


def five_geometry():
    old = edges(B)
    for i,j in combinations(range(16),2):
        # Certify one component nonzero on the entire parameter domain.
        assert any(nonzero(q) for q in cross(v[i],v[j]))
        p = dot(v[i],v[j])
        if (i,j) in old:
            assert not p
        elif (i,j) in extra:
            assert p==extra[i,j]
            # No additional contacts at the completion, even off this locus.
            y = cross(v[i],v[j])
            for k in set(range(16))-{i,j}:
                assert nonzero(dot(y,v[k]))
        else:
            assert nonzero(p)


def six_example():
    coeff = [(1,8,-23),(-5,5,-2),(-17,-4,1),(-1,-1,-1),(-17,7,28),
             (-7,-2,-1),(-1,3,1),(-1,1,5),(1,1,0),(0,1,4),(-1,4,-1),
             (1,1,-2),(-1,1,0),(0,-4,1),(7,1,4),(0,0,1),(1,0,0),(0,1,0)]
    w = [[{(0,0):c} if c else {} for c in z] for z in coeff]
    for i,j in combinations(range(18),2):
        assert any(cross(w[i],w[j]))
        assert (not dot(w[i],w[j]))==((i,j) in edges(six))


def selections(bases,n,pair=()):
    g = [0]*n
    for i,j in edges(bases) | ({pair} if pair else set()):
        g[i] |= 1<<j
        g[j] |= 1<<i
    assert {t for t in combinations(range(n),3)
            if set(combinations(t,2))<=edges(bases)|({pair} if pair else set())}==set(bases)
    return Counter(tuple(i for i in (0,1,2,3,4,17) if c>>i&1)
                   for c in colours(g,bases))


if __name__=='__main__':
    assert __debug__
    five_geometry()
    six_example()
    assert selections(six,18)=={p:2 for p in combinations((0,1,2,3,4,17),2)}
    generic = selections(B,16)
    expected = {(i,):2 for i in range(5)}
    expected.update({p:1 for p in combinations(range(5),3)
                     if p not in ((0,1,2),(0,3,4))})
    assert generic==expected
    for e in extra:
        actual = selections(B,16,e)
        assert len(actual)==11 and sum(actual.values())==15
        assert all((i,) in actual for i in range(5))
        print(e, sorted((generic-actual).elements()))
