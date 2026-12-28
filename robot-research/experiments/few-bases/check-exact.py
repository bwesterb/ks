# own exact check over Z[sqrt2]: vectors (x sqrt2, y, z) or general p + q sqrt2 per coordinate; optional list of demanding bases
import re,sys,itertools
def num(s):
    s=s.strip().replace('*','').replace('√2','r').replace('sqrt2','r').replace('s2','r')
    p=q=0
    for t in re.findall(r'[+-]?[^+-]+',s):
        if 'r' in t: c=t.replace('r',''); q+=int(c) if c not in('','+','-') else int(c+'1')
        else: p+=int(t)
    return p,q
def col(n,A,T):
    def go(one,zero,T):
        T=[t for t in T if not any(one>>v&1 for v in t)]
        if not T: return True
        t=min(T,key=lambda t:sum(not zero>>v&1 for v in t))
        for v in t:
            if not zero>>v&1:
                if go(one|1<<v,zero|A[v],T): return True
                zero|=1<<v
        return False
    return go(0,0,T)
def run(f,g=None):
    R=[(lambda x:tuple((x[2*i],x[2*i+1]) for i in range(3)))(list(map(int,l.split()))) for l in open(f) if l.strip() and l[0]!='#']; n=len(R); assert all(len(r)==3 for r in R)
    def dot(u,v): return (sum(a[0]*b[0]+2*a[1]*b[1] for a,b in zip(u,v)),sum(a[0]*b[1]+a[1]*b[0] for a,b in zip(u,v)))
    def par(u,v):
        for i,j in ((0,1),(0,2),(1,2)):
            m=lambda a,b:(a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
            if m(u[i],v[j])!=m(u[j],v[i]): return False
        return True
    assert all(any(c!=(0,0) for c in r) for r in R) and not any(par(u,v) for u,v in itertools.combinations(R,2)),'zero or equal rays'
    A=[0]*n; P=0
    for i,j in itertools.combinations(range(n),2):
        if dot(R[i],R[j])==(0,0): A[i]|=1<<j; A[j]|=1<<i; P+=1
    T=[(i,j,k) for i in range(n) for j in range(i) for k in range(j) if A[i]>>j&1 and A[i]>>k&1 and A[j]>>k&1]; D=T
    if g:
        D=[tuple(map(int,re.findall(r'\d+',l))) for l in open(g) if re.findall(r'\d',l) and l[0]!='#']; lo=min(v for t in D for v in t); S={frozenset(t) for t in T}; print('  bases listed',len(D),'all bases of the set:',all(frozenset(t) in S for t in D),'first index',lo)
    mx=max(sum(v in t for t in D) for v in range(n))
    print(f,n,'rays',P,'pairs',len(T),'bases; demanding',len(D),'; at most',mx,'on a ray; colourable:',col(n,A,D),'; rays needed',sum(col(n,A,[t for t in D if v not in t]) for v in range(n)),'; demanding bases needed',sum(col(n,A,[t for t in D if t!=d]) for d in D),flush=True)
for a in sys.argv[1:]: run(*a.split(':'))
