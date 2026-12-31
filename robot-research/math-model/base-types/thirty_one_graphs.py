"""056bp38. Rigid contact graphs on nine disjoint bases at E=31."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import sys
from complete_seven import Poly
from nine_fields import strip,K,reduce_ray


def bits(m):
    while m:
        yield (m&-m).bit_length()-1
        m&=m-1


def triples(g):
    return [(i,j,k) for i,x in enumerate(g) for j in bits(x&((1<<i)-1))
            for k in bits(x&g[j]&((1<<j)-1))]


def graphs(path,count):
    rows=Path(path).read_text().splitlines()
    assert len(rows)==count
    for row in rows:
        misses=[0]*9
        g=[0]*27

        def edge(i,j):
            g[i]|=1<<j
            g[j]|=1<<i

        for i in range(9):
            for j in range(3):
                edge(3*i+j,3*i+(j+1)%3)
        for (i,j),m in zip(combinations(range(9),2),map(int,row.split()),strict=True):
            # In every candidate the two bases are disjoint.
            assert 0<=m<288 or 432<=m<624
            if m<288:
                edge(3*i+m//96,3*j+m//32%3)
            else:
                misses[i]+=1
                misses[j]+=1
        assert sum(misses)==10 and max(misses)==2
        yield tuple(g)


def canonical(g):
    # Split cells by neighbour counts, preserving the order of cells
    # already distinguished. Individualise a vertex in the first tie.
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
            return tuple(sum(1<<j for j,b in enumerate(p) if g[a]>>b&1) for a in p)
        k=next(i for i,s in enumerate(h) if len(s)>1)
        return min(search(h[:k]+[[v],[x for x in h[k] if x!=v]]+h[k+1:])
                   for v in h[k])

    return search([range(len(g))])


def roots(g):
    # Two disjoint contacting bases. Put their contact first in each.
    for a,b in combinations(triples(g),2):
        if set(a)&set(b):
            continue
        for i in a:
            for j in b:
                if g[i]>>j&1:
                    yield (i,*[k for k in a if k!=i],j,*[k for k in b if k!=j])


def route(g,initial,stop):
    # Heuristic degree estimates for choosing a short construction
    # with several additional equations. Only one route is required.
    p=dict(zip(initial,(0,0,0,0,1,2)))
    un=set(range(len(g)))-p.keys()
    Q=[]
    R=[]
    while un and len(R)<stop:
        candidates=[]
        for i in un:
            neigh=sorted((p[j],j) for j in bits(g[i]) if j in p)
            if len(neigh)>=2:
                candidates.append((neigh[0][0]+neigh[1][0],-len(neigh),i,neigh))
        if not candidates:
            return None
        h,_,i,ns=min(candidates)
        un.remove(i)
        p[i]=h+1
        Q.append((i,ns[0][1],ns[1][1]))
        for z,j in ns[2:]:
            R.append(z+h+2)
    if len(R)<2:
        return None
    return (sorted(R)[1],sum(sorted(R)[:3]),len(Q),tuple(Q),initial)


def dot(G,u,v):
    return sum(a*b*c for a,b,c in zip(G,u,v))


def normal(G,u,v):
    return tuple((u[i-2]*v[i-1]-v[i-2]*u[i-1])*G[i-2]*G[i-1] for i in range(3))


def initial(x,y,o,z):
    return (x*y*(o+x),x,o),((o,z,z),(z,o,z),(z,z,o),(z,o,o),(o,o,-x),(-o,y,-x*y))


x=Poly({(1,0):1})
y=Poly({(0,1):1})
one=Poly(1)
zero=Poly(0)


def equations(g,R):
    _,_,_,Q,seed=R
    G,A=initial(x,y,one,zero)
    h=dict(zip(seed,A))
    E=[]
    for i,j,k in Q:
        assert g[i]>>j&1 and g[i]>>k&1 and j!=k
        p=strip(normal(G,h[j],h[k]),(x,y,one+x,one+y))
        for a in bits(g[i]):
            if a in h and a not in (j,k):
                q=dot(G,p,h[a])
                if q:
                    E.append(q)
        h[i]=p
    return E


def divide(p,q):
    # Exact division of sparse integer polynomials, with verification.
    old=p
    z=zero
    a,b=max(q)
    d=q[a,b]
    while p:
        i,j=max(p)
        if i<a or j<b or p[i,j]%d:
            return None
        t=Poly({(i-a,j-b):p[i,j]//d})
        z=z+t
        p=p-t*q
    assert old==z*q
    return z


def definite(p):
    return bool(p) and (min(p.values())>0 or max(p.values())<0)


def primitive(p):
    if not p:
        return p
    d=gcd(*p.values())
    if p[max(p)]<0:
        d=-d
    return Poly({k:v//d for k,v in p.items()})


def gcdu(a,b):
    # Univariate Euclidean algorithm over Q with coefficients
    # scaled to primitive integers after each subtraction.
    if not a:
        return primitive(b)
    if not b:
        return primitive(a)
    while b:
        j=max(b)
        while a and max(a)>=j:
            i=max(a)
            a=primitive(a*b[j]-x**(i[0]-j[0])*b*a[i])
        a,b=b,a
    return primitive(a)


def swap_terms(p,swap):
    return {(j,i) if swap else (i,j):v for (i,j),v in p.items()}


def solve(E,extra_ratios=(),extra_factors=()):
    if any(map(definite,E)):
        return []
    # Trial relations y=a(x)/b(x), with optional swap. Each must
    # come from exact division of one of the computed equations.
    ratios=list(extra_ratios)+[(1,1),(1,x),(x,1),(1,x+1),(x,x+1),(x+1,x),(1-x,x),(1-x,x+1),
            (x-1,x+1),(1-x-x*x,x*x),(1-x*x,x*x),(x*x-x-1,x),
            (2*x*x+x,x+1),(1-x,x*x)]
    factors=list(extra_factors)+[x-1,x-2,2*x-1,4*x-5,x*x-2,2*x*x-1,x*x+x-1,x*x-x-1,
             x*x+2*x-1,x*x-2*x-1,x**3+x*x-1]
    for swap in (False,True):
        for a,b in ratios:
            a,b=Poly(a),Poly(b)
            assert min(b.values())>0
            cert=Poly(swap_terms(y*b-a,swap))
            if not any(definite(divide(q,cert)) for q in E):
                continue
            u=zero
            for q in E:
                w=swap_terms(q,swap)
                m=max(j for i,j in w)
                f=sum(c*x**i*a**j*b**(m-j) for (i,j),c in w.items())
                u=gcdu(u,f)
            if not u:
                continue
            out=[]
            for h in factors:
                if divide(u,h):
                    while v:=divide(u,h):
                        u=v
                    out.append((swap,a,b,h))
            if definite(u):
                return out
    return None


def setup(g):
    for stop in (5,20):
        R=min(d for u in roots(g) if (d:=route(g,u,stop)))
        s=solve(equations(g,R))
        if s is not None:
            return R[-1],s
    raise AssertionError(g)


def positive(a,h):
    # The candidate polynomial has exactly one positive root.
    signs=[v>0 for k,v in sorted(h.items())]
    assert sum(i!=j for i,j in zip(signs,signs[1:]))==1

    def at(t):
        return sum(c*t**i for (i,j),c in h.items())

    lo,hi=Fraction(0),Fraction(10)
    assert at(lo)<0<at(hi)
    for k in range(24):
        z=(lo+hi)/2
        if at(z)>0:
            hi=z
        else:
            lo=z
    assert sum(c*(lo if c>0 else hi)**i for (i,j),c in a.items())>0


def realize(g,seed,record,verify=positive,select=None):
    swap,a,b,h=record
    d=max(h)[0]
    k=h[d,0]
    assert 1<=d<=4 and k>0
    # The monic polynomial for u=k*t, and an irreducibility check.
    f=tuple(h.get((i,0),0)*k**(d-1-i) for i in range(d))+(1,)
    p=2 if d!=2 or f[1]%2 else 3
    if select is None:
        K.select(f,p)
    else:
        select(f)
    t=K([0,Fraction(1,k)])

    def val(u):
        return sum(c*t**i for (i,j),c in u.items())

    z=val(a)*val(b).inverse()
    if d==1 and (z[0]<=0 or t[0]<=0):
        return 'sign'
    G,C=initial(*((z,t) if swap else (t,z)),K(1),K(0))
    if not all(G):
        return 'zero'
    G=reduce_ray(G)
    h0=dict(zip(seed,map(reduce_ray,C)))
    while len(h0)<len(g):
        for i in range(len(g)):
            if i in h0:
                continue
            u=[h0[j] for j in bits(g[i]) if j in h0]
            if len(u)<2:
                continue
            q=normal(G,u[0],u[1])
            if not any(q):
                return 'collapse'
            h0[i]=reduce_ray(q)
            break
        else:
            raise AssertionError(g)
    P=[h0[i] for i in range(len(g))]
    if len(set(P))<len(P):
        return 'repeat'
    for i,j in combinations(range(len(g)),2):
        per=not dot(G,P[i],P[j])
        if per!=bool(g[i]>>j&1):
            return 'more' if per else 'less'
    verify(a,h)
    return G,P,f


def realizations(first,second):
    # Consume each yield before advancing. The field type K uses
    # the current monic polynomial, reset by each call to realize.
    labels=[*graphs(first,181),*graphs(second,437)]
    gs=sorted(set(map(canonical,labels)))
    assert len(gs)==85
    count=Counter()
    degrees=Counter()
    for i,g in enumerate(gs):
        seed,s=setup(g)
        if not s:
            count['no-root']+=1
        good=0
        for q in s:
            z=realize(g,seed,q)
            if isinstance(z,str):
                count[z]+=1
                continue
            good+=1
            count['good']+=1
            degrees[len(z[2])-1]+=1
            assert good<=1
            yield i,g,z
    assert count=={'good':78,'sign':2,'zero':1,'less':1,'no-root':6}
    assert degrees=={1:51,2:26,3:1}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts=Counter()
    for i,g,(G,A,f) in realizations(*sys.argv[1:]):
        counts[f]+=1
    print(sorted(counts.items()))
