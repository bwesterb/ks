"""Finite local-degree calculation for notes 026b and 026c. Standard Python 3."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi

# k=m+q+z. A ray of type (m,q) is written as the decimal integer 10m+q.
Z={'C':0,'W':1,'L':0}
COUNT={'C':4,'W':16,'L':9}
VALUE={'C':10,'W':36,'L':54}
PP=[0,-39,-11,-3,3,11,39]
PC=[0,-15,-15,-15,-15,-15,-13]
U=[0,234938,469875,562925,622096]
A,B=155524,26240

def local(role,t):
    m,q=divmod(t,10)
    k=m+q+Z[role]
    # Number of ordered centre pairs accounted for by this ray.
    a=Z[role]+q
    paid=a*(a-1)+(q if role=='C' else 0)
    if m==0:
        price=0
    elif role=='C':
        price=-(m-q)*PC[7-k]
    else:
        price=(m-q)*PP[k]+q*PC[k]
    return VALUE[role]-(15*m-price-5*paid),paid,k

def check_prices():
    for k in range(1,7):
        for j in range(1,8-k):
            assert PP[k]+PP[j]<=0 and PC[k]-PC[7-j]<=0
    assert 60+sum(COUNT[r]*VALUE[r]for r in COUNT)==1162
    assert (2*f(pi/4)-f(pi/2)).hi*10**7<=A*S
    assert (3*f(pi/6)-2*f(pi/4)).hi*10**7<=B*S
    assert (3*f(pi/3)-2*f(pi/2)).hi*10**7<=U[1]*S
    for m in (2,3,4):
        assert ((4+m)*f(2*pi/(4+m))-4*f(pi/2)).hi*10**7<=U[m]*S

@lru_cache(None)
def profiles(role,budget):
    n=COUNT[role]
    limit=4 if role=='C' else 5
    types=[]
    for m in range(limit+1):
        for q in range(m+1):
            t=10*m+q
            if m+q+Z[role]>limit:continue
            cost,paid,k=local(role,t)
            assert cost>=0
            if cost<=budget:types.append(t)

    def visit(i,left,used,seq):
        if len(seq)==n:
            m=sum(t//10 for t in seq)
            q=sum(t%10 for t in seq)
            p_ends=[]
            c_ends=[]
            for t in seq:
                d,r=divmod(t,10)
                k=d+r+Z[role]
                p_ends.extend([k]*(d-r))
                c_ends.extend([k]*r)
            yield seq,m,q,left,used,p_ends,c_ends
            return
        for j in range(i,len(types)):
            t=types[j]
            cost,paid,k=local(role,t)
            if cost<=left and used+paid<=12:
                yield from visit(j,left-cost,used+paid,seq+(t,))

    return list(visit(0,budget,0,()))

def match(a,b):
    # Largest first at one end, smallest first at the other.
    return len(a)==len(b) and all(j+k<=7 for j,k in zip(sorted(a),sorted(b,reverse=True)))

@lru_cache(None)
def loose_by_totals(budget):
    result={}
    for l in profiles('L',budget):
        result.setdefault(l[1:3],[]).append(l)
    return result

def candidates(extra=38):
    slack=1162-30*extra
    for c,mc,qc,left_c,used_c,cp,cc in profiles('C',slack):
        if qc%2 or not match(cc,cc):continue
        if sum(U[t//10] for t in c)+50*A+(2*extra-mc-50)*B<10**7:continue
        ncc=qc//2
        for w,mw,qw,left_w,used_w,wp,wc in profiles('W',left_c):
            if used_c+used_w>12:continue
            # A wing's q neighbours are distinct centres.
            if any(t%10>sum(y//10+y%10<=7-(t//10+t%10+1) for y in c)
                   for t in w): continue
            totals=(2*extra-mc-mw,mc-qc-qw)
            for l,ml,ql,left_l,used_l,lp,lc in loose_by_totals(left_w).get(totals,[]):
                gap=12-used_c-used_w-used_l
                if gap<0 or 5*gap>left_l:continue
                if not match(wc+lc,cp) or not match(wp+lp,wp+lp):continue
                for nll in range(4):
                    nwl=ml-ql-2*nll
                    if (mw-qw-nwl)%2:continue
                    nww=(mw-qw-nwl)//2
                    if not (0<=nwl<=2*(12-ql)):continue
                    if not (0<=nww<=3*(6-ncc)-qw):continue
                    # Every WW uses a wing of k<=3. Each loose k>=4
                    # has at most two loose neighbours.
                    need=sum(max(0,t//10-t%10-2) for t in l if t//10+t%10>=4)
                    if sum(k<=3 for k in wp)<nww+need:continue
                    assert len(wp+lp)%2==0
                    h=len(wp+lp)//2
                    if extra==38:assert Counter(wp+lp)=={3:h,4:h}
                    yield c,w,l,(ncc,qw,ql,nww,nwl,nll)

def compressed(p):
    return ' '.join(f'{t:02d}x{a}' for t,a in Counter(p).items())

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    check_prices()
    if sys.argv[1:]==['37']:
        rows=list(candidates(37))
        assert len(rows)==732
        for c,w,l,n in rows:print(*c,*w,*l,*n)
        raise SystemExit
    assert len(sys.argv)==1
    rows=list(candidates())
    for c,w,l,n in rows:print(compressed(c),'|',compressed(w),'|',compressed(l),'|',n)
    assert rows==[
        ((20,21,21,22),(20,)*4+(21,)*3+(30,)*9,(30,)*8+(31,),(2,3,1,8,22,2)),
        ((21,)*4,(20,)*4+(21,)*4+(30,)*8,(30,)*8+(40,),(2,4,0,6,24,2)),
        ((21,)*4,(20,)*4+(21,)*3+(30,)*9,(30,)*8+(31,),(2,3,1,8,22,2)),
        ((21,21,22,30),(20,)*5+(21,)*3+(30,)*8,(30,)*7+(31,31),(2,3,2,9,19,3)),
    ]
