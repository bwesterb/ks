# Exact check of the certificates cert2*.jsonl.gz (made by a linear program).  Python integers and fractions only.
# A line: {"g6": graph, "U": {k: [num,den]}, "rows": [[v,x,y,z,mult],...], "pairs": [[v,w,witness,end],...]}
# Meaning: U[k] is a PROVED upper bound for cos^2 of the angle of two 1s refuted by propagation with at most k derived 1s.
# Claim checked: sum over rows of mult * (c(v,x)+c(v,y)+c(v,z) - 1) = 0 is impossible with 0 <= c <= bound.
# Optional "paths": [[p,a,b,q,mult],...] with mult > 0: c(p,q)+c(p,b)+c(a,q) >= 1 for a path p - a - b - q.
# Optional "edges": [[w,a,b,mult],...] with mult < 0: the inequality c(w,a)+c(w,b) <= 1 for an edge ab (the third ray of a, b exists).
import sys,json,gzip
from fractions import Fraction as F
ALLOWED={2:F(1,9),3:F(201,1000),4:F(7,20),5:F(3,5)}       # the proved bounds (notebook/27); a certificate may not use others
def graph(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        x=ord(ch)-63; bits+=[(x>>i)&1 for i in (5,4,3,2,1,0)]
    adj=[[False]*n for _ in range(n)]; p=0
    for j in range(n):
        for i in range(j):
            if bits[p]: adj[i][j]=adj[j][i]=True
            p+=1
    return n,adj
def isbase(adj,b): return len(set(b))==3 and adj[b[0]][b[1]] and adj[b[0]][b[2]] and adj[b[1]][b[2]]
def derived(adj,ones,c,b,p1,p2):
    # c gets 1: base b contains c, its other rays are 0 because they are orthogonal to the 1s p1, p2
    if not isbase(adj,b) or c not in b: return False
    a1,a2=[x for x in b if x!=c]
    return p1 in ones and p2 in ones and adj[a1][p1] and adj[a2][p2]
def witness(adj,v,w,wit,end):
    """number of derived 1s of a valid refutation of v = w = 1, or None"""
    if v==w or adj[v][w]: return None
    ones=[v,w]
    for c,b,p1,p2 in wit:
        if not derived(adj,ones,c,b,p1,p2): return None
        ones.append(c)
    if end[0]=='ones':
        return len(wit) if end[1] in ones and end[2] in ones and adj[end[1]][end[2]] else None
    if end[0]=='zeros':
        c,b,p1,p2,of=end[1:]
        return len(wit)+1 if derived(adj,ones,c,b,p1,p2) and of in ones and adj[c][of] else None
    return None
def check(d):
    n,adj=graph(d['g6']); U={int(k):F(a,b) for k,(a,b) in d['U'].items()}
    if any(k not in ALLOWED or U[k]<ALLOWED[k] for k in U): return False
    bound={}
    for v,w,wit,end in d['pairs']:
        k=witness(adj,v,w,wit,end)
        if k is None: return False
        k=max(k,2)
        if k in U: bound[min(v,w),max(v,w)]=min(U[k],bound.get((min(v,w),max(v,w)),F(1)))
    r={}; S=0
    for v,x,y,z,m in d['rows']:
        if not isbase(adj,(x,y,z)) or v in (x,y,z) or not 0<=v<n: return False
        S+=m
        for u in (x,y,z): key=(min(u,v),max(u,v)); r[key]=r.get(key,0)+m
    for w,a,b,m in d.get('edges',[]):
        if not (m<0 and adj[a][b] and a!=b and w not in (a,b) and 0<=w<n): return False
        S+=m
        for u in (a,b): key=(min(u,w),max(u,w)); r[key]=r.get(key,0)+m
    for p,a,b,q,m in d.get('paths',[]):
        # c(p,q)+c(p,b)+c(a,q) >= 1 for a path p - a - b - q (product of sines), multiple > 0
        if not (m>0 and adj[p][a] and adj[a][b] and adj[b][q] and len({p,a,b,q})==4): return False
        S+=m
        for u,v in ((p,q),(p,b),(a,q)): key=(min(u,v),max(u,v)); r[key]=r.get(key,0)+m
    top=F(0)
    for (a,b),m in r.items():
        if m>0 and not adj[a][b]: top+=m*bound.get((a,b),F(1))
    return top<S
if __name__=='__main__':
    good=bad=none=0; rows=[]; used={}
    for line in (gzip.open if sys.argv[1].endswith('.gz') else open)(sys.argv[1],'rt'):
        d=json.loads(line)
        if d.get('rows') is None: none+=1; continue
        if check(d): good+=1; rows.append(len(d['rows']))
        else: bad+=1
    rows.sort()
    print(sys.argv[1],': valid certificates',good,' invalid',bad,' no certificate',none, (' rows: least %d median %d most %d'%(rows[0],rows[len(rows)//2],rows[-1]) if rows else ''))
