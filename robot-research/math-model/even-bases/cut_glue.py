"""Reattach missing marks and assemble both sides at the four marks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys
from cut_checks import model, P, proj
from singleton_obstructions import colours, indices


def positions(A,W):
    # At (x,j,k,l) the only unavailable odd triple (j,k,l) has
    # j=x=1, k=l=0. Allow both orders of the last two marks.
    for x in sorted(set(range(18))-set(P)):
        if any(A[x]>>v&1 for v in P):
            continue
        masks = proj(W,P+(x,))
        for i,j in enumerate(P):
            if (8+(1<<i)) not in masks:
                k,l = (v for v in P if v!=j)
                yield x,j,k,l
                yield x,j,l,k


def restore(n,x,j,k,l,g):
    if l<n:
        yield g
        return
    bases = [(a,b,c) for a,b,c in combinations(range(n),3)
             if g[a]&g[b]&(1<<c) and g[a]>>b&1]
    W = list(colours(g,bases))
    # Enumerate neighbourhoods in descending order of vertex.
    allowed = [sum(1<<b for b in range(a) if not g[a]>>b&1 and not g[a]&g[b])
               for a in range(n)]
    can = ((1<<n)-1)&~((1<<x)|(1<<j)|(1<<k))
    must = sum(1<<i for i in indices(can) if g[i].bit_count()<3)
    if k<n:
        need = [h for h in W if bool(h>>j&1)==bool(h>>k&1)]
    else:
        need = [h for h in W if not h>>j&1]

    def eligible(Y,p):
        if all(Y&h for h in need):
            yield Y
        for i in indices(p):
            yield from eligible(Y|(1<<i),p&allowed[i])

    def attach(q,Y):
        return [(v|(1<<len(q))) if Y>>i&1 else v for i,v in enumerate(q)]+[Y]

    if k<n:
        for Y in eligible(0,can):
            if not must&~Y:
                yield attach(g,Y)
    else:
        for Y,Z in combinations_with_replacement(eligible(0,can),2):
            if must&~(Y|Z) or (Y&Z).bit_count()>1:
                continue
            if all((Y|Z)&h for h in W):
                yield attach(attach(g,Y),Z)


def assemble(A,g,marks,perm):
    M = dict(zip(marks,perm))
    for i in range(len(g)):
        if i not in M:
            M[i] = 18+len(M)-4
    G = A+[0]*(len(g)-4)
    for i,t in enumerate(g):
        for j in indices(t):
            G[M[i]] |= 1<<M[j]
    if all((u&v).bit_count()<=1 for u,v in combinations(G,2)):
        return G


if __name__=='__main__':
    assert __debug__
    A,W = model(True)
    pos = list(positions(A,W))
    assert len(pos)==12
    R,H,F = Counter(),Counter(),Counter()
    for line in sys.stdin:
        n,x,j,k,l,*g = map(int,line.split())
        assert len(g)==n
        miss = (k>=n)+(l>=n)
        R[n,miss] += 1
        for h in restore(n,x,j,k,l,g):
            H[n,miss] += 1
            for s in pos:
                G = assemble(A,h,[x,j,k,l],s)
                if G:
                    F[n,miss] += 1
                    print(*G)
    print(R,H,F,file=sys.stderr)
