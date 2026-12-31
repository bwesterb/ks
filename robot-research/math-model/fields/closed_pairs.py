"""Pair counts for closed sets in graphs without a 4-cycle, 049zi."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from nine_outsiders import matchings


def graphs():
    source=Path(__file__).resolve().parents[1]/"interior"/"generate.cpp"
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/"eight"
        subprocess.run(["g++","-std=c++20","-O2","-DKS_INTERIORS=8",
                        source,"-o",exe],check=True)
        words=subprocess.check_output([exe],text=True).splitlines()
    for word in words:
        n=ord(word[0])-63
        H=[set() for _ in range(n)]
        for t,(i,j) in enumerate((i,j) for j in range(n) for i in range(j)):
            if (ord(word[1+t//6])-63)>>(5-t%6)&1:
                H[i].add(j)
                H[j].add(i)
        if all(len(x)>=2 for x in H):
            yield H


def roles(H):
    V=set(range(len(H)))
    T=[set((i,j,k)) for i,j,k in combinations(V,3)
       if i in H[j] and j in H[k] and k in H[i]]
    covered=set().union(*T)
    independent=[]
    for b in range(1<<len(H)):
        U={i for i in V if b>>i&1}
        if (all(U.isdisjoint(H[i]) for i in U)
                and all(U&t for t in T)):
            independent.append(U)
    for M in matchings(H,covered,V):
        R=M+[{v} for v in V-set().union(*M)]
        label={v:i for i,G in enumerate(R) for v in G}
        m=len(R)
        # Bit d of good says the support-selection mask d extends.
        all_status=(1<<(1<<m))-1
        hits=[sum(1<<d for d in range(1<<m) if d>>i&1) for i in range(m)]
        good=0
        for U in independent:
            live=all_status
            for i,G in enumerate(M):
                if not G&U:
                    live&=hits[i]
            for v in U&covered:
                live&=~hits[label[v]]
            good|=live
        yield T,M,R,all_status^good,hits


def partitions(R,H):
    m=len(R)
    conflict=[0]*m
    for i,j in combinations(range(m),2):
        if any(v in H[w] or H[v]&H[w] for v in R[i] for w in R[j]):
            conflict[j]|=1<<i

    def back(i,classes,index):
        if i==m:
            yield index
            return
        for j,t in enumerate(classes):
            if t&conflict[i]:
                continue
            more=classes[:]
            more[j]|=1<<i
            yield from back(i+1,more,index+[j])
        yield from back(i+1,classes+[1<<i],index+[len(classes)])

    yield from back(0,[],[])


def witnesses(H,R,bad,hits):
    m=len(R)
    for zero in range(1<<m):
        live=bad
        for i in range(m):
            if zero>>i&1:
                live&=~hits[i]
        if any(not (live&~hit) for hit in hits):
            continue
        required={(i,j) for i,j in combinations(range(m),2)
                  if not (live&~hits[i]&~hits[j])}
        for index in partitions(R,H):
            E={(min(index[i],index[j]),max(index[i],index[j]))
               for i,j in required}
            if all(a!=b for a,b in E):
                yield zero,E


def two_disjoint(E):
    return any(a not in (c,d) and b not in (c,d)
               for (a,b),(c,d) in combinations(E,2))


def roots(H,T,unsupported,known):
    for _ in range(len(H)):
        known=known|{i for i in range(len(H))
                     if len(H[i]&known)+(i not in unsupported)>=2}
    if len(known)==len(H):
        return 0
    return 1+min((roots(H,T,unsupported,known|t)
                  for t in T if t.isdisjoint(known)
                  and all(i not in unsupported or H[i]&known for i in t)),
                 default=99)


def main():
    totals=Counter()
    values={}
    fields=Counter()
    for H in graphs():
        h=len(H)
        for T,M,R,bad,hits in roles(H):
            totals[h]+=1
            for zero,E in witnesses(H,R,bad,hits):
                z=zero.bit_count()
                e=(zero&((1<<len(M))-1)).bit_count()
                values.setdefault((h,z,e),[]).append(len(E))
                assert h==8 and not z or two_disjoint(E)
                if h==8 and not z and len(E)==1:
                    assert len(T)==3 and len(M)==2
                    assert sorted(len(t&u) for t,u in combinations(T,2))==[0,0,1]
                # In a different use of zero, mark only roles with
                # no support. Matched roles must now be unmarked.
                if e:
                    continue
                W=set().union(*(G for i,G in enumerate(R) if zero>>i&1))
                if any(len(H[i])<3 for i in W):
                    continue
                d=roots(H,T,W,set())
                fields[h,len(T),len(W),d]+=1
                assert len(W)<=1 and (not W or h==8)
                assert d<=2 and (h!=7 or d==1)
    print("Graph and matching counts",sorted(totals.items()))
    print("Pair counts by h, zero roles, zero matched roles")
    for key,v in sorted(values.items()):
        print(key,len(v),min(v),max(v))
    print("Root counts by h, triangles, absent supports, steps")
    for key,v in sorted(fields.items()):
        print(key,v)


if __name__=="__main__":
    main()
