import itertools,collections,random
from math import gcd
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(v):
    g=gcd(gcd(v[0],v[1]),v[2])
    if g==0: return None
    for x in v:
        if x:
            if x<0:g=-g
            break
    return (v[0]//g,v[1]//g,v[2]//g)
CK=None
def colour(n,A,T,V):
    col={}
    def asg(v,c,tr):
        if v in col: return col[v]==c
        col[v]=c;tr.append(v)
        if c==1:
            for w in A[v]:
                if w in V and not asg(w,0,tr): return False
        for t in TV[v]:
            z=[x for x in t if col.get(x)==0]
            if len(z)==3: return False
            if len(z)==2:
                u=[x for x in t if x not in z][0]
                if not asg(u,1,tr): return False
        return True
    TT=[t for t in T if all(x in V for x in t)]
    TV=collections.defaultdict(list)
    for t in TT:
        for x in t: TV[x].append(t)
    def rec():
        best=None
        for t in TT:
            if any(col.get(x)==1 for x in t): continue
            fr=[x for x in t if x not in col]
            if best is None or len(fr)<len(best): best=fr
        if best is None: return True
        for x in best:
            tr=[]
            if asg(x,1,tr) and rec(): return True
            for y in tr: del col[y]
        return False
    return dict(col) if rec() else None
def graph(R):
    n=len(R);A=[[j for j in range(n) if j!=i and dot(R[i],R[j])==0] for i in range(n)]
    S=[set(a) for a in A]
    return A,[(i,j,k) for i in range(n) for j in A[i] if j>i for k in A[j] if k>j and k in S[i]]
if __name__=="__main__":
    grid=sorted({norm(v) for v in itertools.product(range(-2,3),repeat=3) if any(v)})
    A,T=graph(grid);print(len(grid))
    for s in range(200):
        rng=random.Random(s);V=set(range(len(grid)));o=list(V);rng.shuffle(o)
        for v in o:
            if colour(0,A,T,V-{v}) is None: V.discard(v)
        if len(V)==31: break
    R=[grid[v] for v in sorted(V)]
    A,T=graph(R);print(len(R),sum(map(len,A))//2,len(T));print(R)
    import json;json.dump(R,open('ck31.json','w'))
    # geometric symmetries: signed perms (and all orthogonal maps permuting rays)
    n=len(R);D=sorted(len(a) for a in A);print(D)
    S=set(R);G=[]
    for p in itertools.permutations(range(3)):
        for e in itertools.product([1,-1],repeat=2):
            f=lambda v:norm((v[p[0]],e[0]*v[p[1]],e[1]*v[p[2]]))
            if all(f(v) in S for v in R): G.append((p,e))
    print("signed perm sym",len(G),G)
    # A classes
    cnt=collections.Counter();deg={}
    for a,b in itertools.combinations(R,2):
        x=norm(cross(a,b))
        if x not in S: deg[x]=[i for i in range(n) if dot(R[i],x)==0]
    E={(i,j) for i in range(n) for j in A[i]}
    for x,N in deg.items():
        tri=sum((i,j) in E for i,j in itertools.combinations(N,2))
        cnt[len(N),tri]+=1
    print("D1",len(deg),sorted(cnt.items()))
