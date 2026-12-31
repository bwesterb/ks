"""Verify the nine-vertex extension tests of 049zf §6."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile


def graphs():
    source=Path(__file__).resolve().parents[1]/"interior"/"generate.cpp"
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/"nine"
        subprocess.run(["g++","-std=c++20","-O2","-DKS_INTERIORS=9",
                        source,"-o",exe],check=True)
        words=subprocess.check_output([exe],text=True).splitlines()
    for word in words:
        if ord(word[0])!=9+63:
            continue
        H=[set() for _ in range(9)]
        for t,(i,j) in enumerate((i,j) for j in range(9) for i in range(j)):
            if (ord(word[1+t//6])-63)>>(5-t%6)&1:
                H[i].add(j)
                H[j].add(i)
        if all(len(x)>=2 for x in H):
            yield H


def matchings(H,on_triangles,left):
    if not left:
        yield []
        return
    i=min(left)
    if i in on_triangles:
        yield from matchings(H,on_triangles,left-{i})
    for j in H[i]&left:
        if H[i].isdisjoint(H[j]):
            for rest in matchings(H,on_triangles,left-{i,j}):
                yield [{i,j}]+rest


def check(H):
    V=set(range(9))
    triangles=[set((i,j,k)) for i,j,k in combinations(V,3)
               if i in H[j] and j in H[k] and k in H[i]]
    covered=set().union(*triangles)
    independent=[]
    for b in range(1<<9):
        S={i for i in V if b>>i&1}
        if (all(S.isdisjoint(H[i]) for i in S)
                and all(S&t for t in triangles)):
            independent.append(S)
    for M in matchings(H,covered,V):
        roles=M+[{v} for v in V-set().union(*M)]
        label={v:i for i,G in enumerate(roles) for v in G}
        m=len(roles)
        # Bit d of good says the support-selection mask d extends.
        all_status=(1<<(1<<m))-1
        hits=[sum(1<<d for d in range(1<<m) if d>>i&1) for i in range(m)]
        good=0
        for T in independent:
            live=all_status
            for i,G in enumerate(M):
                if not G&T:
                    live&=hits[i]
            for v in T&covered:
                live&=~hits[label[v]]
            good|=live

        def safe(U):
            bad=all_status^good
            for i in U:
                bad&=~hits[i]
            return not bad

        r=next(k for k in range(4)
               if any(safe(U) for U in combinations(range(m),k)))
        if r==3:
            triples=[set(U) for U in combinations(range(m),3) if safe(U)]
            assert set.union(*triples)==set(range(m))
            assert all(any(v in t for t in triangles) for v in
                       V-set().union(*M))
            for G in M:
                assert G&covered
            # Which roles could share one support?
            repeats=[]
            for i,j in combinations(range(m),2):
                if any({i,j}<=U for U in triples):
                    continue
                if any(v in H[w] or H[v]&H[w]
                       for v in roles[i] for w in roles[j]):
                    continue
                repeats.append((i,j))
            if repeats:
                assert len(triangles)==4 and len(M)==1 and len(repeats)<=2
            assert len(roles)-len(repeats)>=6
        yield r,(len(triangles),len(M))


def main():
    total=Counter()
    residual=Counter()
    for H in graphs():
        for r,case in check(H):
            total[r]+=1
            if r==3:
                residual[case]+=1
    print(sorted(total.items()))
    print(sorted(residual.items()))
    assert sum(total.values())==337 and total[3]==32


if __name__=="__main__":
    main()
