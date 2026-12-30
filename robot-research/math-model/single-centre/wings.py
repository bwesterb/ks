"""Directed angular calculation for the six leaves of a threefold centre."""
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, I, pi, f, sin, cos, sqrt
from contacts import UNIT, A, B, shared

HALF=180  # number of half-degrees in a quadrant


@lru_cache(None)
def F(j):
    # A quarter-degree grid, also used at half-angles.
    return f(pi*j/720)


def quarter_penalties():
    assert (2*F(180)-F(360)).hi*UNIT < S*A
    assert (3*F(120)-2*F(180)).hi*UNIT < S*B
    assert (4*F(90)-F(360)).hi*UNIT < S*(A+2*B-170000)
    def deficit(j,n):
        t=max(2*j,min(2*j+2,360//(n+1)))
        return ((n+1)*F(360//(n+1))-F(t)-n*f(pi*(360-t)/(720*n))).lo
    return [max(0,min(deficit(j,1),deficit(j,2))) for j in range(HALF)]


def losses():
    sn=[sin(pi*i/720) for i in range(361)]
    cs=[cos(pi*i/720) for i in range(361)]
    l=[sn[j]/cs[j] for j in range(181)]
    # h_i = tan(45 degrees - s_i/2)
    h=l[::-1]
    result=[[0]*HALF for _ in range(HALF)]
    for i in range(1,HALF-1):
        den=2*pi*(2+h[i]**2)*sqrt(2+h[i]**2)
        for j in range(1,HALF):
            w=h[i+1]-l[j+1]
            if w.lo<=0:
                continue
            a=cs[2*j]/sn[2*j]+1/cs[2*i+2]
            r=1-cs[2*i]+l[j]*sn[2*i]
            height=min((w/a).lo,r.lo)
            assert height>=0
            d=I(height,height)
            result[i][j]=(d*(w-a*d/2)/den).lo
    return result


@lru_cache(None)
def tangent(t):
    # G(t/360) and derivative with respect to the argument of G.
    c=cos(pi*t/1440)
    return 2*F(t),c/sqrt(1+c*c)


def centre(i,j,k):
    # Intervals [i,i+1], [j,j+1], [k,k+1] in half-degrees.
    t,p=tangent(360-2*i)
    u,q=tangent(360-2*j)
    v,r=tangent(360-k)
    val=t+u+2*v-6*F(360)
    # Decrease the tangent by the least loss over offsets summing to d.
    d=180-i-j-k
    assert 0<=d<=3
    return val.hi-sum(sorted([p.lo,q.lo,r.lo])[:d])//180


def verify():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    D=quarter_penalties()
    L=losses()
    @lru_cache(None)
    def wing(a,b):
        return min(170000*S//UNIT,
                   min(p+x+y for p,x,y in zip(D,L[a],L[b])))
    best=S
    count=0
    for i in range(61):
        for j in range(i,(180-i)//2+1):
            for k in range(max(j,177-i-j),min(179,180-i-j)+1):
                count+=1
                w=4*(wing(i,j)+wing(i,k)+wing(j,k))
                saving=shared(3,2)*S//UNIT-centre(i,j,k)+w
                best=min(best,saving)
    print('gap boxes',count,'minimum saving, rounded down in units of 1e-8',
          best*UNIT//S)
    assert best*UNIT>600000*S


if __name__=='__main__':
    verify()
