"""056bp39. Fixed outside rays and all old colours of 056bp38."""
from itertools import combinations
import sys
from thirty_one_graphs import bits,dot,normal,realizations,triples


def palette(g):
    tr=[sum(1<<j for j in t) for t in triples(g)]

    def walk(k,s,ban):
        if k==len(tr):
            yield s
        elif s&tr[k]:
            yield from walk(k+1,s,ban)
        else:
            for i in bits(tr[k]&~ban):
                yield from walk(k+1,s|(1<<i),ban|g[i])

    return list(walk(0,0,0))


# Reductions of the monic polynomial in the integer ring modulo 16111.
mod=16111
roots={(-5,1):5,(-2,0,1):5328,(-1,1,1):3922,(-1,0,1,1):2731,
       (-1,1):1,(-2,1):2,(-1,2,1):5327,(-1,-2,1):5329,(-1,-1,1):3923}


def outside(g,z,i):
    G,A,f=z
    a=roots[f]
    assert not sum(c*a**j for j,c in enumerate(f))%mod

    def val(x):
        assert all(isinstance(c,int) for v in x for c in v)
        return tuple(sum(c*a**j for j,c in enumerate(v))%mod for v in x)

    M=val(G)
    V=list(map(val,A))

    def per(m,n,p,q):
        # A nonzero residue rejects. Confirm every zero in the number field.
        d=M[0]*m[0]*n[0]+M[1]*m[1]*n[1]+M[2]*m[2]*n[2]
        return d%mod==0 and not dot(G,p,q)

    D={}
    for u,v in combinations(range(27),2):
        if g[u]&g[v]:
            continue
        x=normal(G,A[u],A[v])
        r=val(x)
        s=1<<u|1<<v
        for j in range(27):
            if j not in (u,v) and per(r,V[j],x,A[j]):
                s|=1<<j
        D[s]=(x,r)

    C=palette(g)
    S=list(D)
    pairs=lambda s:sum(bool(g[u]>>v&1) for u,v in combinations(bits(s),2))
    E=[(j,k) for (j,(x,r)),(k,(y,t)) in combinations(enumerate(D.values()),2)
       if per(r,t,x,y)]
    print(i,len(C),len(D),len(E))
    print(*g)
    print(*C)
    print(*S)
    for u,v in E:
        print(u,v)
    return len(C),len(D),max(a.bit_count() for a in D),max(map(pairs,S)),len(E)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rows=[outside(g,z,i) for i,g,z in realizations(*sys.argv[1:])]
    print(-1)
    for col in zip(*rows):
        print(min(col),max(col),sum(col),file=sys.stderr)
