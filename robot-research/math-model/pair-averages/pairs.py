"""Check the local inequalities and the twelve-basis specialisations of 086."""
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def price(r, s, k):
    if (r, s) == (1, 1):
        return -1 if k <= 2 else 0 if k == 3 else 1 if k <= 5 else 2
    if (r, s) == (2, 2):
        return max(-1, min(k-3, 2))
    if r == 2:
        return min(2, k-1)
    return max(-2, min(k-5, 2))


def tables():
    for r, s in ((1,1),(2,1),(2,2)):
        for k in range(s, 11):
            for h in range(r, 11):
                assert price(r,s,k)+price(s,r,h) <= min(4,max(0,k+h-6))
    for r in (1, 2):
        for z in range(2*r+1):
            worst = []
            for k in range(8):
                rows = []
                for m in range(k+1):
                    q = k-z-m
                    if not 0 <= q <= m:
                        continue
                    L = 2*m
                    if m > q:
                        L -= (m-q)*price(r,1,k)
                    if q:
                        L -= q*price(r,2,k)
                    if r == 2:
                        L -= int(m == q == 1)
                    rows.append(L)
                worst.append(max(rows,default=0))
            assert max(worst) == ((6,4,3)[z] if r == 1 else max(0,2-z))
            print(r,z,*worst)


def patterns():
    # 056r supplies the early lower bounds through b.allowed.
    sys.path.insert(0,str(ROOT/'flat-cycles'))
    from seven_patterns import b
    groups = Counter()
    for i, g in enumerate(b.family(29),1):
        if i in (21,22):
            continue  # 066f
        if any(len(neighbours)==3 and sum(len(g[j])-1 for j in neighbours)>1
               for neighbours in g):
            continue  # 056av
        keys,codes,_ = b.data(g)
        ell = keys.count(())
        delta = sum(max(0,c//10+c%10-2) for c in codes)
        c = codes.count(10)
        E = max(26,next(b.allowed(29,g,True))[0])  # 066f and 056r
        if i in (26,30,39,43,46,47):
            E = max(E,27)  # 066g and 066e
        if i in (33,41,44,51):
            E = max(E,28)  # 066h
        if i in (45,52,53):
            E = max(E,29)  # 066h
        W = 4*E-96-3*ell-delta-c
        print(i,ell,delta,c,E,W,(W+1)//2,W+c)
        groups[W>0,W+c>0]+=1
    print(groups)


if __name__ == '__main__':
    tables()
    patterns()
