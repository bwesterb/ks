"""linked.py SYSTEM DIRECTIONS : test of the theorem on linked gaps (notebook 29, section 1).

SYSTEM: ck31, peres33 or a file of ../loose-bases.  For every needed right angle one colouring that breaks only that one;
for random directions p: is there a chain from it to a base with p in its gap?  Python 3, no packages."""
import sys,math,itertools,random; import os; H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H+'/../../writeup/figures']
from fig import system,unit
R=H+'/../loose-bases/'
def rd(f): return [unit(tuple(float(x) for x in l.split())) for l in open(R+f) if l.strip() and l[0]!='#']
name=sys.argv[1]; V=rd(name) if name.endswith('txt') else [unit(v) for v in system(name)]; n=len(V); random.seed(5)
d=lambda a,b:sum(x*y for x,y in zip(a,b)); A=[{j for j in range(n) if j!=i and abs(d(V[i],V[j]))<1e-9} for i in range(n)]; T=[t for t in itertools.combinations(range(n),3) if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]
E=[(u,v) for u in range(n) for v in A[u] if u<v and not A[u]&A[v]]
def one(B,forced):
    o0=set(forced); z0=set().union(*(B[v] for v in o0)); out=[]
    TT=T[:]; random.shuffle(TT)
    def go(o,z):
        if out or o&z: return
        L=[(sum(v not in z for v in t),t) for t in TT if not o&set(t)]
        if not L: out.append(o); return
        k,t=min(L); f=[v for v in t if v not in z]; random.shuffle(f)
        for v in f: go(o|{v},z|B[v])
    go(o0,z0); return out[0] if out else None
C=[]
for e in E:
    B=[set(x) for x in A]; B[e[0]].discard(e[1]); B[e[1]].discard(e[0]); c=one(B,e)
    if c: C.append((e,c))
bad=tot=0; link=miss=0
for e,c in C:
    for _ in range(int(sys.argv[2])):
        p=unit([random.gauss(0,1) for _ in range(3)]); cap={v for v in range(n) if d(p,V[v])**2>.5}
        D=c^cap; Q=[x for x in e if x in D]; seen=set(Q)
        while Q:
            u=Q.pop()
            for w in A[u]&D:
                if w not in seen: seen.add(w); Q.append(w)
        M=[t for t in T if not set(t)&cap]; L=[t for t in M if (set(t)&c)&seen]; tot+=1; bad+=not L; link+=len(L); miss+=len(M)
print(name,n,'rays',len(T),'bases; needed pairs used',len(C),'directions tested',tot,'violations',bad,'| gaps per direction %.2f, linked %.2f'%(miss/tot,link/tot))
