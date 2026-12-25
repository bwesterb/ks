import random,math,sys
from multiprocessing import Pool
S={};L=[l.split() for l in open('ctl.txt')];i=0
while i<len(L): n=int(L[i][1]); S[L[i][0]]=[tuple(map(float,q)) for q in L[i+1:i+1+n]]; i+=n+1
def f(a):
    nm,seed=a;V=S[nm];n=len(V);R=random.Random(seed);d=lambda a,b:sum(x*y for x,y in zip(a,b))
    N=[{j for j in range(n) if j!=i and abs(d(V[i],V[j]))<1e-7} for i in range(n)];T=[(a,b,c) for a in range(n) for b in N[a] if b>a for c in N[a]&N[b] if c>b];s=0;K=1500;m=99
    for _ in range(K):
        u=[R.gauss(0,1) for _ in range(3)];O=set()
        for i in sorted(range(n),key=lambda i:-abs(d(u,V[i]))):
            if not N[i]&O:O.add(i)
        q=sum(not O&set(t) for t in T);s+=q;m=min(m,q)
    return nm,s/K,m
if __name__=='__main__':
  with Pool(8) as p:
      r=p.map(f,[(k,s) for k in S for s in range(4)])
  for k in S: print(k,round(sum(x[1] for x in r if x[0]==k)/4,3),'min',min(x[2] for x in r if x[0]==k))
