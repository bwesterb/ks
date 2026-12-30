"""Finite case split and integer price checks for note 024. Python 3."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi

# Counts and integer probability units
C = 'vxy'
R = dict(v=3,x=2,y=2)
UNIT = 10**8
A, B = 1555240, 262400
FAMILIES = {
    'apart': {'v':3, 'x':2, 'y':2, '':4},
    'joined': {'v':3, 'x':1, 'y':1, 'xy':1, '':5},
}


def subsets(t):
    for k in range(len(t)+1):
        yield from combinations(t,k)


def pairs(t):
    return combinations(t,2)


def G(i,j):
    return 2*f(pi*i/(2*j))


@lru_cache(None)
def shared(k,n):
    if n==0:
        return 0
    if n==1:
        u=((k+1)*G(k,k+1)-k*G(1,1))/2
    else:
        u=((2*k+n)*G(2*k,2*k+n)-2*k*G(1,1))/2
    m=(u.hi*UNIT+S-1)//S
    if k==2 and n==3:
        m=min(m,5556000)  # note 011
    return m


def private(n,d):
    assert d>=0
    return A*min(2*n,d)+B*max(0,d-2*n)


def groups(H, adj, k0):
    """For each group, all multisets of its private rays' contacts."""
    for h,n in H.items():
        p=3-len(h)
        elig=[c for c in C if c not in h and not set(adj[c]).intersection(h)]
        tags=[''.join(u) for u in subsets(elig)
              if all(b not in adj[a] for a,b in pairs(u))]
        out=[]
        for L in combinations_with_replacement(tags,n*p):
            a={c:sum(c in u for u in L) for c in C}
            if any(a[c]>min(n,4-k0[c]) for c in C):
                continue
            if any(a[c]+a[d]>n for c in C for d in adj[c]):
                continue
            normals=Counter(pair for u in L for pair in pairs(sorted(h+u)))
            if any(m>1 for m in normals.values()):
                continue
            out.append((Counter(L),a,normals))
        yield out


def slots(H,adj,E,h,u):
    """Private degree at group h available for extra edges to group u."""
    n,m=H[h],H[u]
    if h==u:
        return 0 if h else n*(n-1)
    if set(h).intersection(u) or any(t in adj[c] for c in h for t in u):
        return 0
    a=sum(E[h][c] for c in u)
    b=sum(E[u][c] for c in h)
    q=n*m-a*m-b*n
    if len(h)==1:
        q=min(q,(3-len(u))*(m-b))
    if len(u)==1:
        q=min(q,(3-len(h))*(n-a))
    if len(h)==len(u)==1:
        r,s=n-a,m-b
        q=min(q,max(0,2*min(r,s)-int(r==s)))
    return q


def cases(family):
    """Generate centres, their private contacts, bounds and local domains."""
    from itertools import product
    H=FAMILIES[family]
    mates=[('x','y')] if 'xy' in H else []
    for extra in subsets([p for p in pairs(C) if p not in mates]):
        if len(extra)+len(mates)==3:
            continue
        adj={c:''.join(t for t in C if (c,t) in mates+list(extra) or
                        (t,c) in mates+list(extra)) for c in C}
        z={c:sum(c in p for p in mates) for c in C}
        k0={c:sum(R[t] for t in adj[c])-z[c] for c in C}
        if max(k0.values())>4:
            continue
        fixed=Counter(pair for c in C for pair in pairs(adj[c]))
        for data in product(*groups(H,adj,k0)):
            common=fixed.copy()
            for _,_,normals in data:
                common.update(normals)
            if any(m>1 for m in common.values()):
                continue
            N={h:L for h,(L,_,_) in zip(H,data)}
            E={h:a for h,(_,a,_) in zip(H,data)}
            k={c:k0[c]+sum(E[h][c] for h in H) for c in C}
            if max(k.values())>4 or any(k[a]+k[b]>7 for a,b in extra):
                continue
            m={c:k[c]-k0[c]+sum(c in p for p in extra) for c in C}
            s=sum(min(shared(R[c],m[c]+z[c]),shared(R[c],m[c])+z[c]*A)
                  for c in C)
            Q={(h,u):slots(H,adj,E,h,u) for h in H for u in H}
            if min(Q.values())<0:
                continue
            D={h:sum(Q[h,u] for u in H) for h in H}
            # Early exit 1. Pool private degrees by group.
            pool=sum(private((3-len(h))*H[h],D[h]+sum(E[h].values())) for h in H)
            if s+pool<UNIT:
                continue
            types={}
            for h in H:
                for u in N[h]:
                    b=sum(R[c]-1 for c in h)+sum(R[c] for c in u)
                    cap=min([5]+[7-k[c] for c in u])
                    types[h,u]=(b,cap-b)
            if any(limit<0 for b,limit in types.values()):
                continue
            # Early exit 2. Maximise each private charge individually.
            top=sum(N[h][u]*private(1,limit+len(u))
                    for (h,u),(b,limit) in types.items())
            if s+top<UNIT:
                continue
            yield H,adj,N,E,m,s,D,types


def rows(state, wing):
    """Each option of a private ray and all the linear inequalities."""
    H,adj,N,E,m,s,D,types=state
    if wing:
        assert m['v']==2
        s-=600000
    maxcount={}
    for c in C:
        for h in H:
            p=0 if c in h or set(adj[c]).intersection(h) else H[h]-E[h][c]
            maxcount[c,h]=(3-len(h))*p
    # Short row names. A dot is the group of loose bases.
    bounds={'g'+(h or '.'):D[h] for h in H}
    for t in (4,5):
        bounds['k'+str(t)]=0
        for c in C:
            for J in subsets(H):
                name=c+str(t)+','.join(h or '.' for h in J)
                bounds[name]=sum(maxcount[c,h] for h in J)
    out={}
    for (h,u),(b,limit) in types.items():
        options=[]
        for d in range(limit+1):
            k=b+d
            cost=private(1,d+len(u))
            if wing and h=='v':
                cost+=170000*max(0,2-d-len(u))
            weights={}
            for row in bounds:
                if row[0]=='g':
                    w=d if row[1:]==(h or '.') else 0
                else:
                    c,t=row[0],int(row[1])
                    if c=='k':
                        w=d*(int(k>=t)-int(k<=7-t))
                    elif c in h+u:
                        w=d*int(k>=t)
                    else:
                        J=row[2:].split(',')
                        w=-int(maxcount[c,h]>0 and (h or '.') not in J and
                               d>0 and k<=7-t)
                weights[row]=w
            options.append((cost,weights))
        out[h,u]=(N[h][u],options)
    return s,bounds,out


def score(system,price):
    s,bounds,out=system
    assert all(type(p) is int and p>=0 for p in price.values())
    s+=sum(p*bounds[r] for r,p in price.items())
    for count,options in out.values():
        s+=count*max(cost-sum(p*w[r] for r,p in price.items())
                     for cost,w in options)
    return s
