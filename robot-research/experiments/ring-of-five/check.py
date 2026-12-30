#!/usr/bin/env python3
"""check.py : checks the certificates order25, 26, 27.jsonl.gz against the lists of candidates in ../../data (or: check.py CERTS LIST).
Whole numbers only.  A certificate adds lines "R v a b c" (base sum = 1), "E v a b" (right angle, <= 1) and "P" (ring of five, <= 2)
with multipliers, so that every pair that is not joined has a total >= 0 and the right sides add up to less than 0."""
import gzip,json,sys,os
from collections import Counter
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../')
def adj(s):
    d=[ord(c)-63 for c in s]; n=d[0]; A=[[0]*n for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            A[i][j]=A[j][i]=d[1+k//6]>>(5-k%6)&1; k+=1
    return n,A
def good(s,cert):
    n,A=adj(s); M=[[0]*n for _ in range(n)]; rhs=0; big=0; P=0
    for k,r,m in cert:
        if type(m) is not int or len(set(r))!=len(r) or not all(type(x) is int and 0<=x<n for x in r): return 'form'
        big=max(big,abs(m))
        if k=='R':
            v,a,b,c=r
            if not(A[a][b]and A[a][c]and A[b][c]): return 'base'
            q=[(v,a),(v,b),(v,c)]; rhs+=m
        elif k=='E':
            v,a,b=r
            if m<0 or not A[a][b]: return 'edge'
            q=[(v,a),(v,b)]; rhs+=m
        elif k=='P':
            if m<0 or len(r)!=5 or not all(A[r[i]][r[(i+1)%5]] for i in range(5)): return 'ring'
            q=[(r[i],r[(i+2)%5]) for i in range(5)]; rhs+=2*m; P+=1
        else: return 'kind'
        for a,b in q: M[min(a,b)][max(a,b)]+=m
    # sum m*lhs <= rhs, c>=0, joined pairs are 0  => contradiction if rhs<0 and every free coefficient >=0
    if rhs>=0: return 'rhs'
    if any(M[i][j]<0 and not A[i][j] for i in range(n) for j in range(i+1,n)): return 'neg'
    return 'ok, rings' if P else 'ok, no ring needed'
def lines(f): return gzip.open(f,'rt') if f.endswith('gz') else open(f)
def run(c,l):
    want={x.split()[0] for x in lines(l) if x.strip() and x[0]!='#'}; n=Counter(); seen=set()
    for x in lines(c):
        g,C=json.loads(x); r=good(g,C); n[r]+=1
        if r[:2]=='ok': seen.add(g)
    print(os.path.basename(c),dict(n),'| candidates',len(want),'without certificate',len(want-seen)); return want<=seen
if __name__=='__main__':
    J=[sys.argv[1:3]] if len(sys.argv)>2 else [(R+'experiments/ring-of-five/order%d.jsonl.gz'%o,R+'data/order%d/candidates.g6'%o) for o in (25,26,27)]
    sys.exit(not all([run(*j) for j in J]))
