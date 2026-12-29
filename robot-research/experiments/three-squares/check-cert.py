#!/usr/bin/env python3
"""check-cert.py FILE.jsonl[.gz] ... : checks the proofs of make-cert.py.  Whole numbers only, no code shared.

Every row holds for squared cosines c(x,y) of real rays (kinds 0, 1, 2 in make-cert.py).  Multiplied as given and
added they say: sum of k(x,y) c(x,y) >= total.  As c is 0 for a right angle and at most 1 otherwise, the left side
is at most the sum of the positive k.  If that is below the total, the rays do not exist."""
import sys,json,gzip
def graph(s):
    n=ord(s[0])-63; bits=''.join(format(ord(c)-63,'06b') for c in s[1:]); E=set(); p=0
    for j in range(1,n):
        for i in range(j):
            if bits[p]=='1': E.add(frozenset((i,j)))
            p+=1
    return n,E
def valid(d):
    n,E=graph(d['g6']); out=set(d['without']); orth=lambda x,y:frozenset((x,y)) in E; k={}; total=0
    for kind,*x,m in d['rows']:
        if type(m) is not int or any(type(v) is not int or not 0<=v<n or v in out for v in x): return False
        if kind==0:
            v,a,b,c=x
            if v in (a,b,c) or not(orth(a,b) and orth(a,c) and orth(b,c)): return False
            P=[(v,a),(v,b),(v,c)]
        elif kind==1:
            a,b,c,u,v,w=x
            if m>0 or len({u,v,w})<3 or not(orth(a,b) and orth(a,c) and orth(b,c) and orth(u,a) and orth(v,b) and orth(w,c)): return False
            P=[(u,v),(u,w),(v,w)]
        elif kind==2:
            p,a,b,q=x
            if m<0 or len(set(x))<4 or not(orth(p,a) and orth(a,b) and orth(b,q)): return False
            P=[(p,q),(p,b),(a,q)]
        else: return False
        total+=m
        for q in P: q=frozenset(q); k[q]=k.get(q,0)+m
    return total>sum(m for q,m in k.items() if m>0 and q not in E)
for f in sys.argv[1:]:
    D=[json.loads(l) for l in (gzip.open if f.endswith('.gz') else open)(f,'rt')]; none=sum(d['rows'] is None for d in D); good=sum(d['rows'] is not None and valid(d) for d in D)
    print(f,'graphs',len(D),'different',len({d['g6'] for d in D}),'valid',good,'invalid',len(D)-good-none,'no proof',none)
