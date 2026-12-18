#!/usr/bin/env python3
# Independent brute force: print the g6 lines (stdin) that are vertex-critical.
# Also asserts every input graph is not 010-colourable.
import sys
from itertools import combinations
def dec(l):
    n=ord(l[0])-63; bits=[]
    for ch in l[1:]:
        x=ord(ch)-63
        bits+=[(x>>k)&1 for k in range(5,-1,-1)]
    adj=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
def colourable(n,adj,removed):
    V=[u for u in range(n) if u!=removed]
    tris=[(a,b,c) for a in V for b in adj[a] if b>a and b!=removed for c in adj[a]&adj[b] if c>b and c!=removed]
    # colour: dict vertex->0/1 ; search over triangles
    def go(i,ones,zeros):
        if i==len(tris): return True   # remaining vertices coloured 0
        t=tris[i]
        k=[u for u in t if u in ones]
        if len(k)>1: return False
        if len(k)==1: return go(i+1,ones,zeros|(set(t)-set(k)))
        for u in t:
            if u in zeros: continue
            if adj[u]&ones: continue
            if go(i+1,ones|{u},zeros|(set(t)-{u})): return True
        return False
    return go(0,frozenset(),frozenset())
for l in sys.stdin:
    l=l.strip()
    if not l: continue
    n,adj=dec(l)
    assert not colourable(n,adj,-1), l
    if all(colourable(n,adj,v) for v in range(n)): print(l)
