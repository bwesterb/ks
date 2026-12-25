# lemma check: two sides forcing a ray to 1 and to 0 / 1,1 glued along a full base.  Upper values for f0,f1 inside real vertex-critical sets:
# S-v for v in one base: base mates forced 0, unique outer neighbour forced 1; reduce greedily to small gadgets.
from cprop import *
import random
random.seed(int(sys.argv[1]))
def forced(n,E,al,v,c):
    # v forced to colour c in the subset al: colourable, and adding the opposite value fails.  value 1: give v two private mates? use direct: restrict
    # v=1 impossible  <=> S + nothing: test by deleting N(v) and v but keeping bases -> emulate with pendant gadget
    m=list(E);k=n
    if c==0: # force v=1: add base {v,p,q} with p,q each killed ... p,q forced 0: use extended colouring check below
        pass
    return None
def solve(n,N,T,al,fix):
    """is there a colouring of subset al with fix"""
    s=dict(fix)
    def ok(s):
        ch=True
        while ch:
            ch=False
            for v,c in list(s.items()):
                if c==1:
                    for w in N[v]:
                        if al[w]:
                            if s.get(w)==1: return None
                            if w not in s: s[w]=0;ch=True
            for t in T:
                if all(al[x] for x in t) and not any(s.get(x)==1 for x in t):
                    f=[x for x in t if x not in s]
                    if not f: return None
                    if len(f)==1: s[f[0]]=1;ch=True
        return s
    def rec(s):
        s=ok(s)
        if s is None: return False
        for t in T:
            if all(al[x] for x in t) and not any(s.get(x)==1 for x in t):
                x=next(x for x in t if x not in s)
                a=dict(s);a[x]=1
                if rec(a): return True
                b=dict(s);b[x]=0
                return rec(b)
        return True
    return rec(s)
best={0:(99,),1:(99,)}
import time;t0=time.time()
L=[l for l in open('real46.txt') if int(l.split()[1])<=36]+[open('known.txt').read().split('\n')[i] for i in (0,1)]
while time.time()-t0<100:
    s=random.choice(L).split();n=int(s[1]);x=list(map(int,s[3:]));E=list(zip(x[::2],x[1::2]));N,T=tris(n,E)
    v=random.choice([v for v in range(n) if sum(v in t for t in T)==1]);al=[1]*n;al[v]=0
    t=[t for t in T if v in t][0];o=[w for w in N[v] if w not in t]
    for c,tg in [(0,random.choice([a for a in t if a!=v]))]+([(1,o[0])] if len(o)==1 else []):
        a=al[:];assert not solve(n,N,T,a,{tg:1-c})
        R=[r for r in range(n) if a[r] and r!=tg];random.shuffle(R)
        for r in R:
            a[r]=0
            if solve(n,N,T,a,{tg:1-c}): a[r]=1
        if sum(a)<best[c][0]: best[c]=(sum(a),s[0],tg,[i for i in range(n) if a[i]]);print(c,best[c],flush=True)
