import json,sys
from base import *
pre,base=sys.argv[1:3]
cs=json.load(open(pre+'.comps.json'));R=[tuple(v) for v in json.load(open(base))];S=set(R)
G=[]
for p in itertools.permutations(range(3)):
    for e in itertools.product([1,-1],repeat=2):
        f=lambda v,p=p,e=e:norm((v[p[0]],e[0]*v[p[1]],e[1]*v[p[2]]))
        if all(f(v) in S for v in R): G.append(f)
W1=[tuple(v) for v in cs[0]];P=[tuple(map(tuple,c)) for c in cs[1]];T=[tuple(map(tuple,c)) for c in cs[2]]
m={}
def g(f,v):
    k=(id(f),v)
    if k not in m:m[k]=f(v)
    return m[k]
def out(name,it):
    C=set();n=0
    for c in it:
        if len(set(c))<len(c) : continue
        n+=1;C.add(min(tuple(sorted(g(f,v) for v in c)) for f in G))
    open(f'{pre}.{name}','w').write("".join(" ".join(f"{t} 0" for v in c for t in v)+"\n" for c in sorted(C)))
    print(name,n,len(C),flush=True)
na=lambda A,B:all(dot(a,b) for a in A for b in B)
out('u11',(c for c in itertools.combinations(W1,2) if dot(*c)))
out('u21',(c+(v,) for c in P for v in W1 if na(c,(v,))))
out('u111',(c for c in itertools.combinations(W1,3) if dot(c[0],c[1]) and dot(c[0],c[2]) and dot(c[1],c[2])))
if len(sys.argv)>3:
    out('u31',(c+(v,) for c in T for v in W1 if na(c,(v,))))
    out('u22',(c+d for c,d in itertools.combinations(P,2) if na(c,d)))
