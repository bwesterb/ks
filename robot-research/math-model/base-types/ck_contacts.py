"""056bp42. The nine- and ten-basis maxima in Conway–Kochen 31."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from thirty_one_graphs import triples


ck=Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
V=[list(map(int,r.split())) for r in ck.read_text().splitlines()[1:]]
assert len(V)==31 and all(len(v)==6 and not any(v[1::2]) for v in V)
W=[tuple(w[::2]) for w in V]
g=[sum(1<<j for j,y in enumerate(W) if not sum(a*b for a,b in zip(x,y)))
   for x in W]
B=triples(g)
assert len(B)==17


def action(swap,sign):
    p=[]
    for a,b,c in W:
        x=(b,-a,sign*c) if swap else (a,b,sign*c)
        p.append(W.index(x if x in W else tuple(-v for v in x)))
    return [B.index(tuple(sorted((p[x] for x in b),reverse=True))) for b in B]


pairs={}
for i,j in combinations(range(len(B)),2):
    if set(B[i])&set(B[j]):
        continue
    for x in B[i]:
        for y in B[j]:
            if g[x]>>y&1:
                assert (i,j) not in pairs
                pairs[i,j]=tuple(sorted((x,y)))


def contacts(m):
    return [pairs[a] for a in combinations(m,2) if a in pairs]


def maximisers(k):
    return [m for m in combinations(range(17),k)
            if len(contacts(m))=={9:31,10:38}[k]]


R=maximisers(9)
T=maximisers(10)
print(R,T)
assert len(R)==4 and len(T)==1
assert set(T[0])==set().union(*R)
orbit=set()
for swap in (False,True):
    for sign in (-1,1):
        p=action(swap,sign)
        orbit.add(tuple(sorted(p[i] for i in R[0])))
assert set(R)==orbit
for m in (R[0],T[0]):
    c=contacts(m)
    print(len(m),len(c),len(set(c)),Counter(Counter(c).values()))
