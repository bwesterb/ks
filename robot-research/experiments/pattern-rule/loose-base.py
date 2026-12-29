"""loose-base.py < graphs.g6 : is a loose base needed to keep its neighbours at 0?  (45 seconds, random order)"""
# loose base B={a,b,c}, v outside neighbour of a: is B needed to keep v at 0?  is the right angle a-v needed?
import sys,time,random,gzip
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

k='input'; L=sys.stdin.read().split(); random.seed(1); random.shuffle(L); t0=time.time()
g=lb=0; near=[0,0]; far=[0,0]; raynone=removable=0; viol=0; edge=[0,0]
for s in L:
    if time.time()-t0>45: break
    n,E=g6(s); N=[0]*n
    for a,b in E: N[a]|=1<<b; N[b]|=1<<a
    T=[(1<<a)|(1<<b)|(1<<c) for a,b in E for c in range(b+1,n) if N[a]>>c&1 and N[b]>>c&1]
    lo=[t for t in T if all(not t&u or t==u for u in T)]
    if not lo: continue
    g+=1
    for B in lo:
        rest=[t for t in T if t!=B]; lb+=1
        rem=not any(col(rest,N,1<<v) for v in range(n)); removable+=rem
        for v in range(n):
            if B>>v&1: continue
            q=bool(col([t for t in rest if not t>>v&1],N,1<<v)); a=N[v]&B; (near if a else far)[q]+=1
            if a:
                i=a.bit_length()-1; M=N[:]; M[i]&=~(1<<v); M[v]&=~a
                # without the right angle a-v: a colouring with a = v = 1 ?
                M2=M[:]; M2[i]|=M[v]; e=bool(col([t for t in T if not t>>i&1 and not t>>v&1],M2,1<<i)); edge[e]+=1; viol+=e and not q
        if not rem:
            for i in range(n):
                if B>>i&1 and not any(col([t for t in rest if not t>>v&1],N,1<<v) for v in range(n) if N[i]>>v&1 and not B>>v&1): raynone+=1
p=lambda x:'%d of %d (%.0f%%)'%(x[1],sum(x),100*x[1]/max(1,sum(x)))
print(k,'graphs with loose bases',g,'loose bases',lb,'removable',removable,'| needed for own neighbour',p(near),'| for other rays',p(far),'| right angle a-v needed',p(edge),'| pair needed but base not (must be 0):',viol,'| rays without a needing neighbour (must be 0):',raynone)
