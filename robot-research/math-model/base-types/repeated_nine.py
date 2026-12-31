"""056bp41. Nine bases with J=31 and a repeated contact witness."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import sys

from thirty_one_graphs import K, reduce_ray
from thirty_one_graphs import bits, canonical, divide, equations, realize, roots, route, solve, x
from thirty_one_graphs import dot, normal, triples


def read(line):
    # Sign matrices, one for each pair in lexicographic order.
    t=list(map(int,line.split()))
    assert sum(m<288 for m in t)==31
    if not any(288<=m<432 for m in t):
        return None
    p=list(range(27))
    edges=[(3*i+j,3*i+(j+1)%3) for i in range(9) for j in range(3)]
    d=[0]*9
    for (i,j),m in zip(combinations(range(9),2),t,strict=True):
        assert 0<=m<624
        if m<288:
            edges.append((3*i+m//96,3*j+m//32%3))
        else:
            d[i]+=1
            d[j]+=1
            if m<432:
                a,b=p[3*i+(m-288)//48],p[3*j+(m-288)//16%3]
                p=[a if q==b else q for q in p]
    assert max(d)==2
    V=sorted(set(p))
    g=[0]*len(V)
    for a,b in edges:
        i,j=V.index(p[a]),V.index(p[b])
        if i==j:
            return None
        g[i]|=1<<j
        g[j]|=1<<i
    if any((u&v).bit_count()>1 for u,v in combinations(g,2)):
        return None
    tr=[sum(1<<V.index(u) for u in p[3*i:3*i+3]) for i in range(9)]
    if not all(a.bit_count()==3 for a in tr) or len(set(tr))<9:
        return None
    seen=set()
    for (i,j),m in zip(combinations(range(9),2),t,strict=True):
        a,b=tr[i],tr[j]
        if (a&b).bit_count()!=(288<=m<432):
            return None
        if a&b:
            continue
        z=[tuple(sorted((u,v))) for u in bits(a) for v in bits(b&g[u])]
        if len(z)!=(m<288):
            return None
        seen.update(z)
    if len(seen)==31:
        return None
    assert 22<=len(g)<=26
    return tuple(g),len(seen)


def records(paths):
    data={}
    cache={}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            t=read(line)
            if t is None:
                continue
            g,e=t
            if g not in cache:
                cache[g]=canonical(g)
            data.setdefault(cache[g],set()).add(e)
    return data


# As in the preceding calculations, the trial factors and linear
# relations are useful only when their divisions are exact.
ratios=[(x-x*x,x*x+1),(1,2),(2,1),(x*x-x,x+1),(x,(x+1)**2),(x+1,2*x+1),(x*x,(x+1)**2),(2*x,x+2)]
factors=[x*x-4*x-4,x-3,3*x-1,x**3-x*x-2*x-1,x*x-3*x+1,
         x**3-2*x*x-x+1,x**3-x*x-2*x+1,x**3+x*x+x-1,x**3+x*x-2*x-1,
         x**3-2*x*x+3*x-1,x*x-x+1,x**3-x*x+2*x-1,3*x*x+x-1,2*x**3+x*x-x-1,
         3*x-2,2*x-5,2*x-3,x**4-2*x-1,x**4+2*x**3-1,2*x**3-3*x-2,2*x**3+2*x*x-1]


def setfield(f):
    n=len(f)-1
    assert 1<=n<=4 and f[-1]==1
    # Irreducibility by trial monic divisors modulo a small prime.
    def irreducible(p):
        for d in range(1,n//2+1):
            for w in product(range(p),repeat=d):
                y=list(f)
                for k in reversed(range(d,n+1)):
                    for j,u in enumerate(w):
                        y[k-d+j]-=y[k]*u
                if all(v%p==0 for v in y[:d]):return False
        return True
    assert any(irreducible(p) for p in (2,3,5,7,11,13,17,19,23,29,31)),f
    K.n,K.f=n,f[:-1]


def positive_root(a,h):
    # At least one real root gives positive parameters. The field
    # computation includes every real root of this irreducible factor.
    def val(t):
        return sum(c*t**i for (i,j),c in h.items())

    lo=0
    z=val(lo)
    assert z
    for k in range(1,129):
        hi=Fraction(k,16)
        w=val(hi)
        if z*w<=0 and sum(c*(lo if c>0 else hi)**i for (i,j),c in a.items())>0:
            return
        lo,z=hi,w
    raise AssertionError((a,h))


def geometry(g):
    for r in sorted(d for u in roots(g) if (d:=route(g,u,20))):
        s=solve(equations(g,r),ratios,factors)
        if s is None:
            continue
        real=[item for item in s if item[-1]!=x*x-x+1 and divide(item[1],item[-1]) is None]
        if len(real)>1:
            continue
        if not real:
            return None
        z=realize(g,r[-1],real[0],positive_root,setfield)
        return None if isinstance(z,str) else z
    raise AssertionError(g)


def closed(g,seed):
    p=sum(1<<j for j in seed)
    while True:
        t=p
        for j,r in enumerate(g):
            if (r&p).bit_count()>=2:
                t|=1<<j
        if t==p:
            return p.bit_count(),p
        p=t


def induced(g,c):
    return tuple(sum(1<<j for j,v in enumerate(c) if g[u]>>v&1) for u in c)


def finish(g,G,P,f):
    P=dict(P)
    while True:
        for i in range(len(g)):
            if i in P:
                continue
            v=[P[j] for j in bits(g[i]) if j in P]
            if len(v)<2:
                continue
            w=normal(G,v[0],v[1])
            if not any(w):
                return []
            P[i]=reduce_ray(w)
            break
        else:
            break
    if len(set(P.values()))!=len(P):
        return []
    for i,j in combinations(P,2):
        if bool(dot(G,P[i],P[j]))==bool(g[i]>>j&1):
            return []
    if len(P)==len(g):
        return [(G,[P[i] for i in range(len(g))],f)]
    T=[t for t in triples(g) if set(t).isdisjoint(P)]
    if not T:
        # The unfixed vertices must form disjoint pairs, all at the
        # same fixed axis, with no other incidents in the old graph.
        missing=set(range(len(g)))-P.keys()
        s=set()
        for u in missing:
            assert g[u].bit_count()==2
            j,=[v for v in bits(g[u]) if v in P]
            k,=[v for v in bits(g[u]) if v in missing]
            assert g[k]>>j&1
            s.add(j)
        assert len(s)==1
        return [(G,[P.get(i) for i in range(len(g))],f)]

    # A missing triangle with one known neighbour for each ray.
    # Work in the rational coordinates of the already placed rays.
    assert len(f)==2
    i,j,k=T[0]
    def target(i):
        u,=[P[b] for b in bits(g[i]) if b in P]
        return u
    r,s,d=map(target,(i,j,k))
    x=normal(G,r,s)
    y=normal(G,r,x)
    assert any(x) and any(y)
    def value(t):
        u=tuple(v+t*w for v,w in zip(x,y))
        v=normal(G,u,s)
        w=normal(G,u,v)
        return dot(G,w,d)[0]
    h=value(0),(value(1)-value(-1))//2,(value(1)+value(-1))//2-value(0)
    assert h[2]
    p,q,r=[a//gcd(*h) for a in h]
    disc=q*q-4*p*r
    if disc<0:
        return []
    z=isqrt(disc)
    if z*z==disc:
        seq=[K(z),K(-z)] if z else [K(0)]
    else:
        f=(-disc,0,1)
        setfield(f)
        G=tuple(map(K,G))
        P={b:tuple(map(K,a)) for b,a in P.items()}
        seq=[K([0,1])]
    out=[]
    for z in seq:
        v=tuple(2*r*K(a)+(z-q)*K(b) for a,b in zip(x,y))
        w=normal(G,v,tuple(map(K,s)))
        if any(w):
            out.extend(finish(g,G,{**P,i:reduce_ray(v),j:reduce_ray(w)},f))
    return out


def moving(g):
    _,m=max(closed(g,u) for u in roots(g))
    c=list(bits(m))
    if len(c)==len(g):
        a=geometry(g)
        return [a] if a else []
    # Exceptional graph developed explicitly in the note.
    if g==(17825792,17301504,8519680,8454144,294912,20987904,18882560,
            8391936,8393344,5247232,2623616,1066112,533248,2232384,
            4261920,25427984,10502152,12591108,6324240,16782338,
            16779777,336960,410144,17006988,9994339):
        f=(-1,1)
        setfield(f)
        G=tuple(map(K,(1,8,1)))
        p={24:(1,0,0),23:(0,1,0),15:(0,0,1),5:(0,1,-8),
           6:(0,1,8),18:(8,-3,0),7:(1,0,1)}
        return finish(g,G,{i:reduce_ray(tuple(map(K,v))) for i,v in p.items()},f)
    a=geometry(induced(g,c))
    if a is None:
        return []
    G,A,f=a
    return finish(g,G,dict(zip(c,A)),f)


def main(paths):
    d=records(paths)
    counts=Counter(map(len,d))
    good=Counter()
    fields=Counter()
    contacts=Counter()
    for i,g in enumerate(sorted(d)):
        a=moving(g)
        if not a:
            continue
        assert len(a)==1
        z=a[0]
        if None in z[1]:
            print("Free",i,len(g),z[1].count(None),flush=True)
        good[len(g)]+=1
        fields[z[2]]+=1
        assert len(d[g])==1
        for e in d[g]:
            contacts[e]+=1
    print('Candidates',len(d),sorted(counts.items()))
    print('Realisations',sum(good.values()),sorted(good.items()))
    print('Polynomials',sorted(fields.items()))
    print('Contacts',sorted(contacts.items()))


if __name__=='__main__':
    assert len(sys.argv)==3
    main(sys.argv[1:])
