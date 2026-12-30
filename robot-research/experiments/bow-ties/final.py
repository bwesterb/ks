#!/usr/bin/env python3
# CERTU final check.  usage: final.py dir E "type=claim;..."
# 1. reads what check.cpp printed (dir/TYPE_lo_hi.chk); 2. the s-boxes cover [0,45] without a gap; 3. the centre boxes of every s-box cover all positions (up to the
# symmetries proved in PROOF.md section 5); 4. every recomputed bound <= claim (integers); 5. knapsack with fractions: sum of charges < 1 for all sum e <= 2E.
import sys,glob,os,json
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr, product
D,E=sys.argv[1],int(sys.argv[2]); claims={tuple(map(int,p.split('=')[0].split(','))):F(p.split('=')[1]) for p in sys.argv[3].split(';')}
def bad(m): print('REJECTED:',m); sys.exit(1)
def images(g,m,full):
    out={g}
    if full:
        r=tuple(sorted(m-1-x for x in g)); q=lambda h: tuple(sorted((x+m//2)%m for x in h)); out|={r,q(g),q(r)}
    return out
def covered(listed,ec,full,maxl):
    seen={}
    def ok(l,g):
        key=(l,g)
        if key in seen: return seen[key]
        m=12<<l
        if any(h in listed.get(l,()) for h in images(g,m,full)): r=True
        elif l>=maxl: r=False
        else: r=all(ok(l+1,c) for c in {tuple(sorted(2*x+b for x,b in zip(g,bits))) for bits in product((0,1),repeat=ec)})
        seen[key]=r; return r
    return all(ok(0,g) for g in cwr(range(12),ec))
for ty,claim in claims.items():
    name=''.join(map(str,ty)); full=ty[0]==ty[1]==ty[2]==ty[3]
    if not full and not (ty[0]==ty[1] and ty[2]<=ty[3]): bad('type not in normal form')
    fs=[]
    for f in glob.glob('%s/%s_*_*.chk'%(D,name)): lo,hi=map(int,os.path.basename(f)[:-4].split('_')[1:]); fs.append((lo,hi,f))
    fs.sort(); at=0; worst=F(0); nb=0
    for lo,hi,f in fs:
        if lo>at: bad('gap in s for %s at %d'%(name,at))
        at=max(at,hi); L=open(f).read().split('\n'); last=[x for x in L if x][-1].split()
        if last[0]!='END': bad('unfinished '+f)
        unit=int(last[last.index('unit')+1]); listed={}; k=0
        for l in L:
            x=l.split()
            if not x or x[0]=='END': continue
            v=list(map(int,x)); g=tuple(v[1:-1])
            if len(g)!=ty[4] or list(g)!=sorted(g): bad('line in '+f)
            b=F(v[-1],unit)
            if b>claim: bad('%s %s: bound %.6f above the claim'%(f,g,b))
            worst=max(worst,b); listed.setdefault(v[0],set()).add(g); k+=1
        if k!=int(last[1]): bad('count '+f)
        if not covered(listed,ty[4],full,max(listed)): bad('centre boxes do not cover: '+f)
        nb+=k
    if at<45000: bad('s not covered up to 45 for '+name)
    print('U(%d,%d;%d,%d;%d) <= %.6f   recomputed largest bound %.6f, %d s-boxes, %d boxes'%(ty+(claim,worst,len(fs),nb)))
# knapsack
T={}
for k,v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../few-bases/greedy-table-safe.json'))).items(): T[tuple(7 if x=='inf' else int(x) for x in k.split(','))]=F(repr(v))
def G(a,b,c):
    t=tuple(sorted((a,b,c))); return F(0) if t[0]==0 else T[t]
def charge(a,b,c,d,e):
    v=G(a,b,e)+G(c,d,e)
    for (p,q,r,s,z),u in claims.items():
        if e<=z and any(x[0]<=y[0] and x[1]<=y[1] and w[0]<=t[0] and w[1]<=t[1] for x,w in ((sorted((a,b)),sorted((c,d))),(sorted((c,d)),sorted((a,b)))) for y,t in ((sorted((p,q)),sorted((r,s))),)): v=min(v,u)
    return v
S=2*E; NEG=F(-1); lo=[NEG]*(S+1); bo=[NEG]*(S+1)
for t in cwr(range(8),3):
    if sum(t)<=S: lo[sum(t)]=max(lo[sum(t)],G(*t))
for p in cwr(range(8),2):
    for q in cwr(range(8),2):
        for e in range(8):
            s=sum(p)+sum(q)+e
            if s<=S: bo[s]=max(bo[s],charge(*p,*q,e))
cur=[F(0)]+[NEG]*S
for unit in [lo]*3+[bo]*4:
    new=[NEG]*(S+1)
    for i,x in enumerate(cur):
        if x>=0:
            for j,y in enumerate(unit):
                if y>=0 and i+j<=S and x+y>new[i+j]: new[i+j]=x+y
    cur=new
m=max(cur); print('E <= %d: largest possible sum of charges = %s = %.6f'%(E,m,m))
if m>=1: bad('sum of charges reaches 1')
print('ACCEPTED: structure 3 loose bases + 4 bow-ties needs at least %d extra right angles (given Theorems A, B, the greedy table and PROOF.md)'%(E+1))
