"""Directed verification of the private replacement inequalities."""
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, cos, sin, sqrt, f, pi

A=155524
R=71000
UNIT=10**7
Q=320
ANGLE=1<<16
SQ3=sqrt(3)
F90=f(pi/2)

def ceil(n,d):
    return -(-n//d)

def H(t):
    return t/sqrt(1+t*t)

@lru_cache(None)
def single(k):
    t=pi*k/ANGLE
    return ceil((f(t)+f(pi/2-t)-F90).hi*UNIT,S)

us=range(Q//2+1)
C=[cos(pi*u/Q) for u in us]
W=[H(c) for c in C]
L=[max(W[u].lo,W[Q//2-u].lo)for u in us]
# For each blocker angle compute the upper endpoint heights and
# the unrestricted winner cap on each cell.
BLOCK=[]
for k in us:
    top=[W[abs(k-u)].hi for u in us]
    v=[max(0,y-l)for y,l in zip(top,L)]
    BLOCK.append((top,[a+b for a,b in zip(v,v[1:])]))

@lru_cache(None)
def bad(k):
    t=pi*k/ANGLE
    c,s=cos(t),sin(t)
    B=[]
    for u in us:
        v=C[Q//2-u]*s
        d=c*c+v*v
        a=(c+v*sqrt(3*d-1))/(SQ3*d)
        b=H((C[u]+v)/c)
        B.append(min(a.lo,b.lo))
    def integral(top,cap):
        v=[max(0,y-l)for y,l in zip(top,B)]
        upper=sum(min(t,a+b)for t,a,b in zip(cap,v,v[1:]))
        return upper
    best=max(integral(top,cap) for top,cap in BLOCK)
    top=[W[0].hi]*len(us)
    gaps=[a-b for a,b in zip(top,L)]
    allupper=integral(top,[a+b for a,b in zip(gaps,gaps[1:])])
    return ceil(UNIT*best,2*Q*S)+ceil(UNIT*50,32*Q*Q),ceil(UNIT*allupper,Q*S)

def verify():
    intervals=[(0,ANGLE//4)]
    n=0
    small=ANGLE
    margins=[10**7,10**7]
    while intervals:
        i,j=intervals.pop()
        v=single(j)
        good=v>A-R
        one,whole=bad(i)
        rem=A+(400 if good else 25000)-v-one
        if good:
            rem=min(rem,2*A+160000-2*v-whole)
        if rem>=0:
            n+=1
            small=min(small,j-i)
            margins[good]=min(margins[good],rem)
        else:
            assert j-i>=2,(i,j,v,bad(i),rem)
            m=(i+j)//2
            intervals.extend([(i,m),(m,j)])
    print('intervals',n,'minimum width',small,'margins',margins)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
