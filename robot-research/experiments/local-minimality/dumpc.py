import json,sys
from base import *
# dumpc.py comps.json idx symmetric-file out ; canonical rep under signed perms preserving base
cs=json.load(open(sys.argv[1]+'.comps.json'));R=[tuple(v) for v in json.load(open(sys.argv[2]))];S=set(R)
G=[]
for p in itertools.permutations(range(3)):
    for e in itertools.product([1,-1],repeat=2):
        f=lambda v,p=p,e=e:norm((v[p[0]],e[0]*v[p[1]],e[1]*v[p[2]]))
        if all(f(v) in S for v in R): G.append(f)
for k in (1,2,3):
    L=cs[k-1]
    if k==1:L=[[v] for v in L]
    C=set(min(tuple(sorted(f(tuple(v)) for v in c)) for f in G) for c in L)
    print(k,len(L),"classes",len(C))
    open(f'{sys.argv[1]}.c{k}','w').write("".join(" ".join(f"{t} 0" for v in c for t in v)+"\n" for c in sorted(C)))
