"""056bp21. Nine geometric bases with excess r >= 2 and contact deficit <= 6."""
from collections import Counter
from itertools import combinations, permutations, product
import sys


def rename(f,p):
    return sum(1 << p[i] for i in range(len(p)) if (f >> i) & 1)


def diagrams():
    # Multiplicity profile in decreasing order, intersections <= 6.
    profiles=[(2,2),(3,),(2,2,2),(3,2),(4,),(2,2,2,2),(3,2,2),(3,3),
              (2,)*5,(3,2,2,2),(2,)*6]
    for freq in profiles:
        n=len(freq)
        points=range(n)
        relabels=[p for p in permutations(points) if all(freq[i]==freq[p[i]] for i in points)]
        possible=list(combinations(points,2))
        seen=set()
        # Each edge accounts for one basis with two repeats.
        for q in range(max(0,sum(freq)-9),sum(freq)//2+1):
            for edges in combinations(possible,q):
                if edges in seen:
                    continue
                degree=Counter(x for e in edges for x in e)
                if any(degree[i]>freq[i] for i in points):
                    continue
                nb=[set() for i in points]
                for i,j in edges:
                    nb[i].add(j)
                    nb[j].add(i)
                if any(nb[i]&nb[j] for i,j in edges):
                    continue
                if any(len(nb[i]&nb[j])>1 for i,j in possible):
                    continue
                autos=[]
                for p in relabels:
                    image=tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in edges))
                    seen.add(image)
                    if image==edges:
                        autos.append(p)
                rows=[(1<<i)|(1<<j) for i,j in edges]
                for i in points:
                    rows+=[1<<i]*(freq[i]-degree[i])
                yield freq,tuple(sorted(rows,reverse=True)+[0]*(9-len(rows))),autos


def sym(rows,autos):
    for p in autos:
        perm=[None]*9
        blocks=[]
        for r in set(rows):
            src=[j for j,t in enumerate(rows) if t==r]
            dst=[j for j,t in enumerate(rows) if t==rename(r,p)]
            blocks.append((src,dst))
        for opts in product(*(permutations(dst) for src,dst in blocks)):
            for js,(src,dst) in zip(opts,blocks):
                for i,j in zip(src,js):
                    perm[i]=j
            yield tuple(perm)


def cases(freq,rows,autos):
    I=sum(n*(n-1)//2 for n in freq)
    D=sum((freq[i]-1)*(freq[j]-1)-1 for i,j in combinations(range(len(freq)),2)
          if any(f>>i&f>>j&1 for f in rows))
    if I+D>6:
        return
    pairs=[(i,j) for i,j in combinations(range(9),2) if not rows[i]&rows[j]]
    sub=[]
    for k in (7,8):
        for t0 in combinations(range(9),k):
            if any(rows[i]&rows[j] for i,j in combinations(t0,2)):
                continue
            t=set(t0)
            req=1 if k==7 else 3
            idx=[q for q,(i,j) in enumerate(pairs) if i in t and j in t]
            extras=[]
            for x in set(range(9))-t:
                e=[q for q,(i,j) in enumerate(pairs)
                   if (i==x and j in t) or (j==x and i in t)]
                extras.append((sum(1<<j for j in e),len(e)-5))
            sub.append((sum(1<<j for j in idx),req,extras))

    def legal(q):
        for m,r,e in sub:
            k=(q&m).bit_count()
            if k<r or (k==r and any((q&w).bit_count()<s for w,s in e)):
                return False
        return True

    syms=list(sym(rows,autos))
    # A third row can already witness a mate contact between these two.
    edges=[i for i,(j,k) in enumerate(pairs) if not any(rows[j]&f and f&rows[k] for f in rows)]
    for j in range(7-I-D):
        seen=set()
        for ids in combinations(edges,j):
            if not legal(sum(1<<k for k in ids)):
                continue
            miss=tuple(pairs[k] for k in ids)
            if miss in seen:
                continue
            for perm in syms:
                seen.add(tuple(sorted(tuple(sorted((perm[i],perm[k]))) for i,k in miss)))
            yield j,6-I-D-j,miss


if __name__=='__main__':
    counts=Counter()
    for c,(f,r,auto) in enumerate(diagrams()):
        for j,d,miss in cases(f,r,auto):
            counts[f]+=1
            print(c,j,d,*r,*(x for q in miss for x in q))
    for f,n in counts.items():
        print(f,n,file=sys.stderr)
