import os; ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../')
# own check: least number of extra pairs so that the greedy table sums to >= 1, by brute recursion over sums of degrees
import json,itertools,functools
d=json.load(open(ROOT+'experiments/few-bases/greedy-table-safe.json'))
G={}
def put(k,v):
    t=k if isinstance(k,(list,tuple)) else [99 if x=='inf' else int(x) for x in k.split(',')]
    G[tuple(sorted(t))]=float(v) if not isinstance(v,(list,dict)) else v
for k,v in (d.items() if isinstance(d,dict) else d): put(k,v)
fin=max(x for k in G for x in k if x<99)
q=lambda x:x if x<=fin else 99
g=lambda a,b,c:(G[tuple(sorted((q(a),q(b),q(c))))] if min(a,b,c)>0 else 0)
# extra-pair ends e per loose base / bow-tie ; best table value for each
def curves(N=30):
    L=[0]*(N+1); W=[0]*(N+1)
    for e in range(N+1):
        L[e]=max((g(a,b,e-a-b) or 0) for a in range(e+1) for b in range(a+1) if e-a-b>=0)
    # bow-tie: common ray has c extra neighbours plus the two mates of the other base
    arm=lambda c:[max((g(c+2,a,e-a) or 0) for a in range(e+1)) for e in range(N+1)]
    for c in range(CENTRE,N+1):
        A=arm(c)
        for e in range(N+1-c):
            for f in range(N+1-c-e): W[c+e+f]=max(W[c+e+f],A[e]+A[f])
    return L,W
CENTRE=1  # least number of neighbours of a bow-tie centre outside its bow-tie (Lemma C); 0 gives 25 and 27
L,W=curves()
def least(l,w):
    b={0:0.0}
    for C in [L]*l+[W]*w:
        n={}
        for s,v in b.items():
            for e,x in enumerate(C):
                if s+e<=70: n[s+e]=max(n.get(s+e,0),v+x)
        b=n
    for s in sorted(b):
        if b[s]>=1: return s,(s+1)//2
print('3 loose + 4 bow-ties: ends, extra pairs >=',least(3,4)); print('5 loose + 3 bow-ties:',least(5,3))
