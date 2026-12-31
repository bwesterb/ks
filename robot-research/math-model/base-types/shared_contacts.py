"""056bp40. Shared contact extremes on eight and nine bases."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile
from thirty_one_graphs import (bits, canonical, dot, equations, normal, realize,
                               roots, route, solve, triples, x)
from thirty_one_additions import palette


def graphs(path,n):
    rows=Path(path).read_text().splitlines()
    assert (n,len(rows)) in ((8,32),(9,15))
    if n==8:
        pairs=list(combinations(range(8),2))
    else:
        pairs=list(combinations(range(5),2))
        pairs.extend((i,j) for j in range(5,9) for i in range(5))
        pairs.extend((i,j) for j in range(5,9) for i in range(5,j))
    assert sorted(pairs)==list(combinations(range(n),2))
    for line in rows:
        t=list(map(int,line.split()))
        assert sum(m<288 for m in t)==(26 if n==8 else 32)
        p=list(range(3*n))
        edges=[(3*i+j,3*i+(j+1)%3) for i in range(n) for j in range(3)]
        for (i,j),m in zip(pairs,t,strict=True):
            assert 0<=m<624
            if m<288:
                edges.append((3*i+m//96,3*j+m//32%3))
            elif m<432:
                a,b=p[3*i+(m-288)//48],p[3*j+(m-288)//16%3]
                p=[a if q==b else q for q in p]
        V=sorted(set(p))
        if n==8 and len(V)==24:
            continue
        g=[0]*len(V)
        for a,b in edges:
            i,j=V.index(p[a]),V.index(p[b])
            assert i!=j
            g[i]|=1<<j
            g[j]|=1<<i
        yield canonical(tuple(g))


def automorphisms(g):
    # Individualise vertices as in canonical(), retaining permutations
    # taking this canonical graph to itself. Any valid subgroup suffices.
    def refine(group):
        while True:
            t={}
            cells=[sum(1<<j for j in c) for c in group]
            for k,r in enumerate(group):
                for i in r:
                    key=(k,*[(g[i]&c).bit_count() for c in cells])
                    t.setdefault(key,[]).append(i)
            out=[t[i] for i in sorted(t)]
            if len(out)==len(group):
                return out
            group=out

    def search(group):
        h=refine(group)
        if len(h)==len(g):
            p=[s[0] for s in h]
            if tuple(sum(1<<j for j,b in enumerate(p) if g[a]>>b&1) for a in p)==g:
                yield p
            return
        k=next(i for i,s in enumerate(h) if len(s)>1)
        for v in h[k]:
            yield from search(h[:k]+[[v],[x for x in h[k] if x!=v]]+h[k+1:])

    return list(search([range(len(g))]))


def geometry(g):
    for r in sorted(d for u in roots(g) if (d:=route(g,u,20))):
        s=solve(equations(g,r),[(x-x*x,x*x+1)],[x*x-4*x-4])
        if s is not None:
            break
    else:
        raise AssertionError(g)
    assert len(s)==1
    z=realize(g,r[-1],s[0])
    assert not isinstance(z,str)
    return z


prime=16007
residues={(-1,1):1,(-2,1):2,(-2,0,1):6619,(-1,2,1):6618,(-4,-4,1):13240}


def emit(i,g,out):
    G,A,f=geometry(g)
    q=len(g)
    a=residues[f]
    assert sum(v*a**k for k,v in enumerate(f))%prime==0

    def val(x):
        assert all(isinstance(c,int) for v in x for c in v)
        return tuple(sum(c*a**j for j,c in enumerate(v))%prime for v in x)

    M=val(G)
    V=list(map(val,A))

    def per(m,n,p,q):
        d=M[0]*m[0]*n[0]+M[1]*m[1]*n[1]+M[2]*m[2]*n[2]
        return d%prime==0 and not dot(G,p,q)

    # Every common normal outside the given graph is determined
    # uniquely by its old support. Store its actual modular reduction.
    D={}
    for u,v in combinations(range(q),2):
        if g[u]&g[v]:
            continue
        w=normal(G,A[u],A[v])
        r=val(w)
        s=1<<u|1<<v
        for j in range(q):
            if j not in (u,v) and per(r,V[j],w,A[j]):
                s|=1<<j
        D[s]=(w,r)
    S=list(D)
    E=[(j,k) for (j,(w,r)),(k,(z,t)) in combinations(enumerate(D.values()),2)
       if per(r,t,w,z)]
    H=[set() for _ in S]
    for j,k in E:
        H[j].add(k)
        H[k].add(j)
    anch={j for j,s in enumerate(S) if any(g[u]&s for u in bits(s))}
    assert all(2<=s.bit_count()<=3+(j in anch) for j,s in enumerate(S))
    assert all(sum(bool(g[u]>>v&1) for u,v in combinations(bits(s),2))<=1 for s in S)
    large=sum(s.bit_count()==4 for s in S)
    assert large<=1
    args=[31-q,
          sum(j in anch and s.bit_count()>=3 for j,s in enumerate(S)),
          sum(j not in anch and s.bit_count()>=3 for j,s in enumerate(S)),
          int(any(H[j]&anch for j in anch)),
          max(map(len,H)),
          max(len(h&anch) for h in H),
          int(any(H[j]&H[k] for j,k in E)),large]

    C=palette(g)
    if len(C)>64:
        # Draw from the whole enumeration to vary the early decisions.
        C=[C[(len(C)*j)//64] for j in range(64)]
    aut=automorphisms(g)
    assert C and aut
    print(i,q,len(C),len(S),len(E),file=out)
    print(*g,file=out)
    print(*C,file=out)
    print(*S,file=out)
    for j,k in E:
        print(j+q+1,k+q+1,file=out)
    print(*M,file=out)
    for v in V:
        print(*v,file=out)
    for w,r in D.values():
        print(*r,file=out)
    masks=[1<<j for j in range(q)]+[0]+S

    def representative(k,s):
        return int(all(masks.index(sum(1<<p[j] for j in bits(s)))>=k for p in aut))

    print(*(representative(k,s) for k,s in enumerate(masks)),file=out)
    out.flush()
    return args,f


def sharp():
    path=Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    rows=path.read_text().splitlines()
    assert rows[0]=='2' and len(rows)==32
    V=[list(map(int,r.split())) for r in rows[1:]]
    assert all(len(v)==6 and not any(v[1::2]) for v in V)
    g=[sum(1<<j for j,y in enumerate(V) if not sum(a*b for a,b in zip(x,y)))
       for x in V]
    for v,w in combinations(V,2):
        assert any(v[i]*w[j]!=v[j]*w[i] for i,j in combinations(range(6),2))
    assert not palette(g)
    B=[sum(1<<i for i in t) for t in triples(g)]
    edges={(j,k) for j,k in combinations(range(len(B)),2)
           if not B[j]&B[k] and any(g[i]&B[k] for i in bits(B[j]))}
    print('CK',len(B))
    for n,target in [(8,25),(9,31),(10,38)]:
        def score(t):
            return sum(e in edges for e in combinations(t,2))
        t=max(combinations(range(len(B)),n),key=score)
        assert score(t)==target
        print(n,target,t)


def main(eight,nine,gen,test,*which):
    e=Counter(graphs(eight,8))
    b=Counter(graphs(nine,9))
    assert (sum(e.values()),len(e),sum(b.values()),len(b))==(24,7,15,11)
    for i,g in enumerate(sorted(e)+sorted(b)):
        if which and str(i) not in which:
            continue
        with tempfile.TemporaryFile(mode='w+') as out:
            args,f=emit(i,g,out)
            p=subprocess.run([gen,*map(str,args)],stdout=out,stderr=subprocess.PIPE,
                             check=True,text=True)
            shapes=sum(int(l.split()[-1]) for l in p.stderr.splitlines())
            out.seek(0)
            r=subprocess.run([test],stdin=out,stderr=subprocess.PIPE,text=True)
            print(i,len(g),f,r.stderr.splitlines()[-1],flush=True)
            r.check_returncode()
            assert shapes==int(r.stderr.splitlines()[-1].split()[0])
    sharp()


if __name__=='__main__':
    main(*sys.argv[1:])
