import sys,json,numpy as np
sys.path.insert(0,'/home/claude/ks-results/agents/tolerance/py')
A='/home/claude/ks-results/agents/'
def ck(): return np.array(json.load(open(A+'t1/ck31.json')),float)
def pe():
    r=2**.5
    return np.array([[a+b*r for a,b in x] for x in json.load(open(A+'t1/peres33.json'))])
def nrm(V): return V/np.linalg.norm(V,axis=1)[:,None]
def orth(V,t=1e-9):
    V=nrm(V);G=np.abs(V@V.T);n=len(V);return [(i,j) for i in range(n) for j in range(i+1,n) if G[i,j]<t]
def rank(V,E):
    V=nrm(V);n=len(V);M=np.zeros((len(E)+n,3*n))
    for k,(a,b) in enumerate(E): M[k,3*a:3*a+3]=V[b];M[k,3*b:3*b+3]=V[a]
    for i in range(n): M[len(E)+i,3*i:3*i+3]=V[i]
    s=np.linalg.svd(M,compute_uv=False);return int((s>1e-7).sum())-n
def line(nm,n,E): return '%s %d %d '%(nm,n,len(E))+' '.join('%d %d'%e for e in E)
def g6(s):
    b=[ord(c)-63 for c in s.strip()];n=b[0];bits=[x>>k&1 for x in b[1:] for k in range(5,-1,-1)]
    return n,[(a,c) for c in range(n) for a in range(c) if bits[c*(c-1)//2+a]]
