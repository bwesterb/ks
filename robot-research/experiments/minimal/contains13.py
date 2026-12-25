import sys,numpy as np,itertools
from collections import Counter
sys.path.insert(0,'/home/claude/ks-results/agents/minimal')
def has(N):
    n=len(N); B=[[] for _ in range(n)]
    for i in range(n):
        for j in N[i]:
            for k in N[i]&N[j]:
                if j<k: B[i].append((j,k))
    for x in range(n):
        if len(B[x])<2: continue
        for y,z in B[x]:
            if not(x<y<z) or len(B[y])<2 or len(B[z])<2: continue
            for p in B[x]:
                if y in p: continue
                for q in B[y]:
                    if x in q: continue
                    for r in B[z]:
                        if x in r: continue
                        ok=[0,0]
                        for a,b,c in itertools.product((0,1),repeat=3):
                            if N[p[a]]&N[q[b]]&N[r[c]]: ok[(a+b+c)%2]+=1
                        if 4 in ok: return True
    return False
def G(n,E):
    N=[set() for _ in range(n)]
    for a,b in E: N[a].add(b);N[b].add(a)
    return N
C=Counter()
for l in open('/home/claude/ks-results/agents/minimal/cand.txt'):
    w=l.split();n=int(w[1]);m=int(w[2]);e=list(map(int,w[3:])); C[has(G(n,[(e[2*i],e[2*i+1]) for i in range(m)]))]+=1
print('candidates 25-27',dict(C)); C=Counter()
for s in open('/home/claude/ks-results/order28/timing/cand.g6'):
    s=s.strip();b=''.join(format(ord(c)-63,'06b') for c in s[1:]);ps=[(i,j) for j in range(28) for i in range(j)]
    C[has(G(28,[p for p,x in zip(ps,b) if x=='1']))]+=1
print('candidates 28',dict(C))
d=np.load('/home/claude/ks-results/agents/minimal/real46.npz',allow_pickle=True);R=Counter()
for k in d.files:
    V=np.array(d[k],float)
    if len(V)>40: continue
    V/=np.linalg.norm(V,axis=1)[:,None];M=abs(V@V.T)<1e-9;n=len(V)
    R[n,has([set(np.nonzero(M[i])[0]) for i in range(n)])]+=1
print('real',sorted(R.items()))
