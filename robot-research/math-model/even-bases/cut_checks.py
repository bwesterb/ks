"""Small checks for parity on a pair of overlapping sides."""
from itertools import combinations, permutations
from prism import (prism, extend, dot, cross, divmod_poly, reduce_ab,
                   add, product as mul, B)
from singleton_obstructions import colours

P = (1,2,17)


def geometry():
    v,f = prism()
    extend(v,f)

    def vanishes(p):
        return not divmod_poly(reduce_ab(p),f)[1]

    for i,j in combinations(P,2):
        for k in set(range(18))-{i,j}:
            assert not vanishes(dot(v[k],cross(v[i],v[j])))
    # Test the squared absolute angle 4/(1+u)^6.
    close = set()
    for i,j in combinations(range(18),2):
        h = dot(v[i],v[j])
        a = mul(h,h)
        for _ in range(6):
            a = mul(a,{(0,0):1,(0,2):1})
        b = mul(dot(v[i],v[i]),dot(v[j],v[j]))
        if vanishes(add(a,{k:-4*w for k,w in b.items()})):
            close.add((i,j))
    triples = [q for q in combinations(range(18),3)
               if set(combinations(q,2))<=close]
    assert triples==[P]


def model(rigid, special=False):
    g = [0]*(18 if rigid else 17)
    bases = B+([(0,3,17)] if rigid else [])
    for b in bases:
        for i,j in combinations(b,2):
            g[i] |= 1<<j
            g[j] |= 1<<i
    if special:
        g[0] |= 1<<3
        g[3] |= 1
    triples = {sum(1<<j for j in b) for b in bases}
    S = {0}
    for b in triples:
        S |= {w^b for w in S}
    other = {w for w in S if 0<w.bit_count()<=4 and w not in triples
             and not any(w^b in triples for b in triples)}
    p = sum(1<<i for i in P)
    assert other==({p}|{b^p for b in triples if b&p} if rigid else {15})
    return g,list(colours(g,bases))


def proj(W,R):
    return {sum((w>>i&1)<<j for j,i in enumerate(R)) for w in W}


def edges(g,R):
    return {(i,j) for i,j in combinations(range(len(R)),2) if g[R[i]]>>R[j]&1}


def overlap():
    A,V = model(True)
    missing = []
    rest = sorted(set(range(18))-set(P))
    for x in rest:
        R = P+(x,)
        types = proj(V,R)
        aim = {m for m in range(16) if (m&7).bit_count()%2
               and not any((m>>i&1) and (m>>j&1) for i,j in edges(A,R))}
        for m in aim-types:
            assert not edges(A,R) and m in (9,10,12)
            missing.append((x,P[(m-8).bit_length()-1]))
    assert missing==[(5,2),(8,17),(9,1),(14,17),(15,1),(16,2)]
    for i,j in combinations(rest,2):
        R = P+(i,j)
        for k,v in enumerate(P):
            if A[i]&A[j]&(1<<v) and A[i]>>j&1:
                assert proj(V,R)=={m for m in range(32) if (m&7).bit_count()%2
                                   and (m&(24|(1<<k))).bit_count()==1}
    for special in (False,True):
        g,W = model(False,special)
        for x in range(3,17):
            # x=3 means an uncovered fifth mark. Keep it zero.
            S = (0,1,2,3) if x==3 else (0,1,2,3,x)
            typ = proj(W,S)
            for i,j in combinations(rest,2):
                for R in permutations(P+(i,j)):
                    if edges(A,R[:len(S)])!=edges(g,S):
                        continue
                    if not typ&proj(V,R):
                        assert special and set(P)<=set(R[:4])
    print('all small checks passed')


if __name__ == '__main__':
    assert __debug__
    geometry()
    overlap()
