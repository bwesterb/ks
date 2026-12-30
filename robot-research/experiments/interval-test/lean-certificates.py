# certificates for the three-halves checker of Interval/HalvesStatement.lean ; own code (graph6 reader, search); usage: python3 -I gen.py OUT.lean MODULE FILE.g6 ...
import sys
from collections import deque
from itertools import combinations
def g6(s):
    b=[ord(c)-63 for c in s.strip()]; n=b[0]; bits=[x>>(5-i)&1 for x in b[1:] for i in range(6)]; E=[];k=0
    for j in range(n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def cert(n,E):
    K=list(E); A=[set() for _ in range(n)]
    for a,b in K: A[a].add(b);A[b].add(a)
    pre=[]
    while True:
        for a,c in combinations(range(n),2):
            m=sorted(A[a]&A[c])
            if len(m)>1: return pre+[('square',a,m[0],c,m[1])]
        T=[(a,b,c) for a in range(n) for b in A[a] if b>a for c in A[a]&A[b] if c>b]
        out={}
        def arcs(l):                                       # neighbours of a literal, with the arc
            v,a,s=l; yield (a,v,s),'.flip'
            if s:
                for b in A[a]: yield (v,b,False),'.edge %d %d %d'%(v,a,b)
            else:
                for t in T:
                    if a in t:
                        for x in t:
                            if x!=a and x in A[v]: z=[y for y in t if y!=a and y!=x][0]; yield (v,z,True),'.row %d %d %d %d'%(v,x,a,z)
        memo={}
        def bfs(l):
            if l not in memo:
                P={l:None}; q=deque([l])
                while q:
                    u=q.popleft()
                    for w,a in arcs(u):
                        if w not in P: P[w]=(u,a); q.append(w)
                memo[l]=P
            return memo[l]
        def path(l,m):
            P=bfs(l)
            if m not in P: return None
            r=[]
            while P[m]: m,a=P[m]; r.append(a)
            return '['+', '.join(r[::-1])+']'
        for v in range(n):
            for z in A[v]:
                h=path((v,z,False),(v,z,True))
                if h: return pre+[('zeroHalf',v,z,h)]
        new=None; H={}
        def half(v,x):
            if (v,x) not in H: H[v,x]=path((v,x,False),(v,x,True))
            return H[v,x]
        for v in range(n):
            for t in T:
                if v in t or A[v]&set(t): continue
                h=[half(v,x) for x in t]
                if all(h): return pre+[('halves',v,*t,*h)]
        for v in range(n):
            for t in T:
                if v in t or A[v]&set(t): continue
                for i in range(3):
                    z=t[i]; x,y=t[i-1],t[i-2]; p=path((v,x,False),(v,y,True))
                    w='(.sum %s)'%p if p else '(.halves %s %s)'%(half(v,x),half(v,y)) if half(v,x) and half(v,y) else None
                    if w: new=(v,x,y,z,w); break
                if new: break
            if new: break
        if not new: return None
        pre.append(('force',)+new); v,x,y,z,w=new; A[v].add(z);A[z].add(v)
def lean(c):
    s='.'+' '.join(map(str,c[-1]))
    for f in c[-2::-1]: s='.'+' '.join(map(str,f))+' ('+s+')'
    return s
if __name__=='__main__':
    out,mod=sys.argv[1:3]; seen=set(); L=[]; bad=0; from collections import Counter; D=Counter()
    for p in sys.argv[3:]:
        for s in open(p):
            s=s.split()[0] if s.strip() else ''
            if not s or s in seen: continue
            seen.add(s); n,E=g6(s); c=cert(n,E)
            if c is None: bad+=1; print('no certificate',p,s); continue
            D[len(c)-1,c[-1][0]]+=1; L.append((s,n,E,lean(c)))
    print(len(L),'certificates',bad,'without; (forced angles, end):',dict(D))
    with open(out,'w') as f:
        f.write('import Interval.Halves\n\n/-! Written by experiments/interval-test/lean-certificates.py: %d graphs with their certificates; one theorem each. -/\n\nnamespace Interval.%s\n\n'%(len(L),mod))
        for i,(s,n,E,c) in enumerate(L):
            f.write('/-- `%s` -/\ndef g%d : Ring.Graph := ⟨%d, [%s]⟩\ntheorem no%d : ¬Ring.Embeddable g%d := halvesSound _ (%s) (by decide +kernel)\n\n'%(s,i,n,', '.join('(%d, %d)'%e for e in E),i,i,c))
        f.write('end Interval.%s\n'%mod)
