"""The two alternative basis completions of 091u. Uses only standard Python."""
from collections import Counter
from itertools import combinations

import marked
from marked import R, cross, dot, choices


def other(i,j,k,w):
    """The slots must be perpendicular to i,j,k. Ray w starts one completion."""
    a,b,c,P = (R[z] for z in (i,j,k,w))
    A = cross(P,a)
    assert not dot(P,a) and dot(b,c)*dot(P,P)==dot(P,b)*dot(P,c)
    C = dot(b,c)*dot(A,A)-dot(A,b)*dot(A,c)
    L = -(dot(P,b)*dot(A,c)+dot(A,b)*dot(P,c))
    assert L
    U = tuple(L*v-C*x for v,x in zip(A,P))
    V = cross(b,U)
    W = cross(U,V)
    assert not dot(U,a) and not dot(V,b) and not dot(W,c)
    return U,V,W


def cases():
    yield R[:16] + list(other(3,10,13,16)) + R[18:]
    yield R[:11] + R[13:18] + list(other(2,5,7,3)) + R[18:]


def check():
    marked.graph()
    for j,V in enumerate(cases()):
        assert len(V)==24 and all(any(v) for v in V)
        assert all(any(cross(V[i],V[k])) for i,k in combinations(range(24),2))
        edges = {(i,k) for i,k in combinations(range(24),2) if not dot(V[i],V[k])}
        bases = [t for t in combinations(range(24),3)
                 if all(e in edges for e in combinations(t,2))]
        assert all(not dot(v,V[23]) for v in V[19:23])
        assert all(dot(v,V[23]) for v in V[:19])
        print('row',7+j,'edges',len(edges),'bases',len(bases))
        if j:
            assert len(edges)==47 and len(bases)==11 and (7,9,18) in bases
            continue
        assert len(edges)==45 and len(bases)==10
        assert not list(choices(edges,bases,{23}))
        assert all(next(choices(edges,[t for t in bases if t!=b],{23}),None)
                   for b in bases)
        assert all(next(choices(edges,[t for t in bases if i not in t],{23}),None)
                   for i in range(23))
        ones = list(choices(edges,bases))
        types = Counter(sum(1 << (i-19) for i in a if 19 <= i <= 22) for a in ones)
        assert len(ones)==len(set(ones))==173 and set(types)==set(range(1,16))
        print('nonzero terminal counts',*[types[i] for i in range(1,16)])

        H = [cross(V[23],v) for v in V[:19]]
        assert all(dot(H[i],H[k]) for i,k in combinations(range(19),2))
        same = [(i,k) for i,k in combinations(range(19),2) if not any(cross(H[i],H[k]))]
        assert same == [(0,1),(2,3),(4,5),(6,7)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    check()
