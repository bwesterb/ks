import sys
sys.path.insert(0,'.')
from embed import parse, plan
from collections import Counter
c=Counter()
for line in sys.stdin:
    if not line.strip(): continue
    n,edges=parse(line)
    adj=[set() for _ in range(n)]
    for a,b in edges: adj[a].add(b); adj[b].add(a)
    bases=[(a,b,x) for a,b in edges for x in adj[a]&adj[b] if x>b]
    if not bases: c['notri']+=1; continue
    best=min(plan(n,adj,b)[1] for b in bases)
    steps,_=plan(n,adj,min(bases,key=lambda b:plan(n,adj,b)[1]))
    c[(best, sum(1 for s in steps if s[1]=='perp'), sum(1 for s in steps if s[1]=='free'))]+=1
print(sorted(c.items()))
