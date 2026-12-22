import json,itertools,collections,sys,time
import numpy as np
from base import *
R=[tuple(v) for v in json.load(open(sys.argv[1] if len(sys.argv)>1 else 'ck31.json'))]
def nrm(X):
    g=np.gcd.reduce(X,axis=1);g[g==0]=1;X=X//g[:,None]
    s=np.where(X[:,0]!=0,np.sign(X[:,0]),np.where(X[:,1]!=0,np.sign(X[:,1]),np.sign(X[:,2])));s[s==0]=1
    return X*s[:,None]
S=set(R);D=[]
for a,b in itertools.combinations(R,2):
    x=norm(cross(a,b))
    if x not in S:S.add(x);D.append(x)
nc=len(R);U=R+D;nu=len(U);A=np.array(U,dtype=np.int64);US=set(U)
L2=[]
for a,b in itertools.combinations(U,2):
    x=norm(cross(a,b))
    if x not in S:S.add(x);L2.append(x)
B=np.array(L2,dtype=np.int64);idx={v:i for i,v in enumerate(L2)}
M=B@A.T==0;deg=M.sum(1);G=(A@A.T==0)
tri=(np.einsum('ij,jk,ik->i',M.astype(int),G.astype(int),M.astype(int))>0)
BB=B@B.T==0
print("U",nu,"L2",len(L2),flush=True)
W1=[L2[i] for i in range(len(L2)) if deg[i]>=3 and tri[i]]
pairs=[]
for i,j in zip(*np.nonzero(np.triu(BB))):
    c=(M[i]&M[j]).any()
    if (c or tri[i]) and (c or tri[j]): pairs.append((L2[i],L2[j]))
W2=set(x for p in pairs for x in p)
print("comp1",len(W1),"comp2",len(pairs),"rays",len(W2))
comps3=set()
# paths s1-y-s3
Y=set(L2[i] for i in range(len(L2)) if tri[i])
for i in range(len(L2)):
    for u in np.nonzero(M[i])[0]:
        y=norm(cross(L2[i],U[u]))
        if y not in US:Y.add(y)
Y=sorted(Y);YA=np.array(Y,dtype=np.int64);MY=YA@A.T==0
print("path middles",len(Y),flush=True)
ok=(MY[:,:nc].sum(1)<=1)&(MY.sum(1)>=1);npath=0
ytri=np.einsum('ij,jk,ik->i',MY.astype(int),G.astype(int),MY.astype(int))>0
for a in np.nonzero(ok)[0]:
    nb=np.nonzero(B@YA[a]==0)[0]
    if len(nb)<2: continue
    c=(M[nb]&MY[a]).any(1)
    good=nb[c|tri[nb]];cg=dict(zip(nb,c))
    for p,q in itertools.combinations(good,2):
        if BB[p,q]: continue
        if ytri[a] or cg[p] or cg[q]:
            comps3.add(frozenset((Y[a],L2[p],L2[q])));npath+=1
print("paths",npath,flush=True)
# triangles with >=1 L2 vertex
nt=0
for i in range(len(L2)):
    s=B[i]
    X=nrm(np.cross(s,A)) # s2 for each u (parallel impossible)
    Z=nrm(np.cross(s,X))
    MX=(X@A.T==0);MZ=(Z@A.T==0)
    g=(MX[:,:nc].sum(1)<=1)&(MZ[:,:nc].sum(1)<=1)&(MX.sum(1)>=1)&(MZ.sum(1)>=1)
    for u in np.nonzero(g)[0]:
        x=tuple(map(int,X[u]));z=tuple(map(int,Z[u]))
        if x in US or z in US: continue
        comps3.add(frozenset((L2[i],x,z)))
print("comps3",len(comps3),"triangles",sum(1 for c in comps3 if all(dot(a,b)==0 for a,b in itertools.combinations(c,2))))
W3=set(x for c in comps3 for x in c);W=set(W1)|W2|W3
print("rays in comps3",len(W3),"universe wild",len(W),"max coord",max(abs(t) for v in W for t in v))
o=sys.argv[2]
def dump(n,Q): open(n,'w').write("\n".join(" ".join(f"{t} 0" for t in v) for v in sorted(Q))+"\n")
dump(o+'.w2',set(W1)|W2);dump(o+'.w3',W)
json.dump([W1,pairs,[sorted(c) for c in comps3]],open(o+'.comps.json','w'))
