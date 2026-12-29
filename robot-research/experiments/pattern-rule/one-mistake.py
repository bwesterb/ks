"""one-mistake.py < graphs.g6 : all colourings that fail at exactly one base; moves the mistake along Kempe chains"""
import sys,time,random
# per system: for ray v and base A not through v: is A needed to keep v at 0 in the set of bases without v?
import sys,itertools,time
from collections import Counter
def g6(s):
    d=[ord(c)-63 for c in s.strip()]; n=d[0]; b=[(x>>k)&1 for x in d[1:] for k in range(5,-1,-1)]
    return n,[p for p,q in zip([(i,j) for j in range(n) for i in range(j)],b) if q]
def col(T,N,one):
    """1-set meeting every base of T, no two adjacent, containing one"""
    def go(L,o,dead):
        L=[t for t in L if not t&o]
        if not L: return o
        b=min(L,key=lambda t:bin(t&~dead).count('1')); f=b&~dead
        while f:
            x=f&-f; f^=x; r=go(L,o|x,dead|N[x.bit_length()-1]|0)
            if r: return r
            dead|=x
        return 0
    return go(T,one,N[one.bit_length()-1])
def one(nm,s,cap=400000):
    t0=time.time(); n,E=g6(s); N=[0]*n
    for a,b in E: N[a]|=1<<b; N[b]|=1<<a
    T=[(1<<a)|(1<<b)|(1<<c) for a,b in E for c in range(b+1,n) if N[a]>>c&1 and N[b]>>c&1]; S={}
    def go(L,o,dead,A):
        if len(S)>cap or time.time()-t0>25: return
        L=[t for t in L if not t&o]
        if not L: S[o]=A; return
        b=min(L,key=lambda t:bin(t&~dead).count('1')); f=b&~dead
        while f: x=f&-f; f^=x; go(L,o|x,dead|N[x.bit_length()-1],A); dead|=x
    for i,A in enumerate(T): go([t for t in T if t!=A],0,A,i)
    K=list(S); full=len(S)<=cap and time.time()-t0<=25
    # swap test on random pairs with different mistakes
    r=random.Random(1); bad=tests=0; ln=[]
    fails=lambda I:[i for i,t in enumerate(T) if not t&I]
    while tests<3000:
        I,J=r.choice(K),r.choice(K); A,B=S[I],S[J]
        if A==B: continue
        tests+=1; D=I^J; C=T[A]&J; F=C; d=0; hit=0
        while F:
            if not hit:
                if any(not J&T[B] and F&I&T[B] for _ in (0,)): hit=1; ln.append(d+1)
            G=0; x=F
            while x: y=x&-x; x^=y; G|=N[y.bit_length()-1]
            F=G&D&~C; C|=F; d+=1
        X=I^C
        if not hit or fails(X)!=[B] or any(X>>a&1 and X>>b&1 for a,b in E): bad+=1
    # hops: a in the failed base gets the 1, its 1-neighbours lose it; still exactly one failure
    par={k:k for k in K}
    def fd(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    stuck=0
    red=lambda I:I
    for I in K:
        t=T[S[I]]; mv=0
        while t:
            a=t&-t; t^=a; X=(I&~N[a.bit_length()-1])|a; f=fails(X)
            if len(f)==1:
                mv=1
                if X in par: par[fd(X)]=fd(I)
        stuck+=not mv
    comp=len({fd(k) for k in K})
    print('%-18s rays %d bases %d | single-mistake colourings %d%s | bases reached %d | swap test: failures %d of %d | chain length mean %.1f max %d | mistake cannot hop %.1f%% | groups under hops %d'%(nm,n,len(T),len(K),'' if full else '+',len(set(S.values())),bad,tests,sum(ln)/max(1,len(ln)),max(ln or [0]),100*stuck/len(K),comp),flush=True)
for s in sys.stdin.read().split(): one(s[:12],s)
