# known rules applied to every sampled uncolourable (edge-critical) subgraph instead of the full graph
from cprop import *
from cuts import sidecuts
from collections import defaultdict,Counter
D=defaultdict(set);tot=Counter()
def test(n,E,g,nm,tag):
    N,T=tris(n,E);d=[len(x) for x in N]
    if any(sum(d[v]==3 for v in t)>=2 for t in T): D[g,tag,'base with two degree-3 rays'].add(nm)
    if any(len(comps(n,N,s))>1 for s in combinations(range(n),2)): D[g,tag,'2-vertex-cut'].add(nm)
    b=sidecuts(n,E,6)
    if min(b.values())<=2: D[g,tag,'edge cut <=2'].add(nm)
    if min(b[k] for k in range(2,7))<=3: D[g,tag,'non-trivial 3-edge-cut (side<=6)'].add(nm)
    if T and any(not any(v in t for t in T) for v in range(n)): D[g,tag,'ray in no base'].add(nm)
seen=set()
for l in open('cand.txt'):
    s=l.split();x=list(map(int,s[3:]));g=s[0][:3];tot[g]+=1;test(int(s[1]),list(zip(x[::2],x[1::2])),g,s[0],'G')
for l in open('cand.ecr'):
    s=l.split()
    if s[0]!='S' or l in seen: continue
    seen.add(l);x=list(map(int,s[4:]));test(int(s[2]),list(zip(x[::2],x[1::2])),s[1][:3],s[1],"G'")
print(tot)
for k in sorted(D): print(k,len(D[k]))
