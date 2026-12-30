"""Directed rational checks for 011. No third-party dependencies."""
from pathlib import Path
import sys
from itertools import combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import S, interval, pi, f, fp

@lru_cache(None)
def G(x, derivative=False):
    a = interval(x.numerator)/x.denominator * pi/2
    return pi*fp(a) if derivative else 2*f(a)

def upper(v, n):
    if v.hi*10**7 >= S*n:
        raise ValueError((v.hi/S, n))

# Formula is sum w * G(a+b*d) + constant.
def peak(t, terms):
    y = -2*G(1)
    slope = interval(0)
    for w,a,b in terms:
        x = F(a)+F(b)*t
        y += G(x)*w.numerator/w.denominator
        k = F(w)*b
        slope += G(x,True)*k.numerator/k.denominator
    # Always enclose the tangent at both ends, including uncertain slope sign.
    left = y-slope*t.numerator/t.denominator
    right = y+slope*(t.denominator-t.numerator)/t.denominator
    print('tangent', t, max(left.hi,right.hi)/S)
    upper(left,555600)
    upper(right,555600)

def check():
    h=F(1,2)
    third=F(1,3)
    peak(h, [(3*h,2*third,0),(1,0,1),(1,1,-1)])
    peak(F(4573,10000), [(2,h,h*h),(h,0,1),(1,1,-1)])
    peak(F(4017,10000), [(1,h,h),(3*h,third,third),(1,1,-1)])
    peak(h, [(1,h,0),(3*h,2*third,0),(h,0,1),(h,1,-1)])
    peak(h, [(3*h,third,0),(1,1,0),(h,0,1),(h,1,-1)])
    peak(third, [(2,h,0),(1,h,h),(h,1,-1)])
    # m=3 E >= 1 special case
    upper((4*G(h)+3*G(2*third)-4*G(1))/2,555600)
    common=[0,310450,469875,555600,622096]
    for m in [1,2,4]:
        upper(((m+4)*G(F(4,m+4))-4*G(1))/2,common[m])
    upper(G(h)-G(1)/2,155524)
    upper((3*G(third)-2*G(h))/2,26240)
    for w in range(6):
        best=(0,())
        for ms in combinations_with_replacement(range(5),w):
            private=33-2*w
            k=62-sum(ms)
            score=sum(common[m] for m in ms)+155524*min(k,2*private)+26240*max(0,k-2*private)
            best=max(best,(score,ms))
        print(w,best)
        if best[0]>=10**7:
            raise ValueError(best)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
