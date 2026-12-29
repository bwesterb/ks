"""check.py FILE... : is every pair named in the file impossible, each end possible by itself, and are the pairs tied as in case B?  A coordinate may contain r = sqrt 2."""
import sys,itertools,math
S=math.sqrt(2)
def num(s):
    import re
    return sum((float(t[:-1]+'1') if t[:-1] in('','+','-') else float(t[:-1]))*S if t.endswith('r') else float(t) for t in re.findall(r'[+-]?[^+-]+',s))
def cols(n,A,T,ones):
    def go(o,z,i):
        while i<len(T) and set(T[i])&o: i+=1
        if i==len(T): return True
        return any(go(o|{v},z|A[v],i+1) for v in T[i] if v not in z and not A[v]&o)
    o=set(ones); z=set().union(*(A[x] for x in o)) if o else set()
    return not(o&z) and go(o,z,0)
for f in sys.argv[1:]:
    P=[];V=[]
    for l in open(f):
        if l.startswith('# pair'): P.append(tuple(map(int,l.split()[2:4])))
        elif l.strip() and l[0]!='#': V.append([num(x) for x in l.split()])
    n=len(V); d=lambda i,j:sum(a*b for a,b in zip(V[i],V[j])); A=[{j for j in range(n) if j!=i and abs(d(i,j))<1e-9} for i in range(n)]; T=[t for t in itertools.combinations(range(n),3) if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]
    same=any(d(i,j)**2>d(i,i)*d(j,j)*(1-1e-9) for i,j in itertools.combinations(range(n),2))
    print(f.split('/')[-1],n,'rays; two equal',same,'|',*['%.2f impossible %s ends %s %s'%(math.degrees(math.acos(abs(d(a,b))/math.sqrt(d(a,a)*d(b,b)))),not cols(n,A,T,(a,b)),cols(n,A,T,(a,)),cols(n,A,T,(b,))) for a,b in P],'| base with a common ray:',any((a in A[p] and x in A[p] and b in A[p] and y in A[p] and x in A[a] and y in A[b]) for p in range(n) for (a,b),(c,e) in [P[:2]] for x,y in ((c,e),(e,c))) if len(P)>1 else '')
