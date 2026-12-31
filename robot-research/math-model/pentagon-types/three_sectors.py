"""Outward angular bounds for the three winners of 055d."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from math import factorial

def angles(N):
    S=10**14
    up=[]
    lo=[]
    for j in range(N+1):
        a,b=[F(j*p,2*N*10**10) for p in (31415926535,31415926536)]
        lower=sum((-b*b)**k/factorial(2*k) for k in range(10))
        upper=sum((-a*a)**k/factorial(2*k) for k in range(9))
        x,y=max(0,lower)**2,upper**2
        up.append(-(-y.numerator*S//y.denominator))
        lo.append(x.numerator*S//x.denominator)
    assert lo==sorted(lo,reverse=True) and up==sorted(up,reverse=True)
    lo.reverse()
    up.reverse()
    # Upper and lower bounds on acos(sqrt(min(1,a/b))) in units pi/(2N).
    def high(a,b):
        if a>=b:return 0
        if a<=0:return N
        return min(N,N+1-bisect_right(up,(a*S)//b))
    def low(a,b):
        if a>=b:return 0
        if a<=0:return N
        return max(0,N-bisect_left(lo,-(-a*S//b)))
    return high,low

def sectors(T,N,H):
    high,low=angles(N)
    p=q=0
    assert H%2==0
    tails=[low(H,H+h)+low(H,2*H-h-1) for h in range(H//2)]
    for j in range(T):
        # p_i is the largest coordinate. The ith winner is perpendicular to e_i.
        if 3*(j+1)**2<T*T or 3*j*j>2*T*T:continue
        w1=max(0,N-2*low((j+1)**2,T*T-(j+1)**2))
        w2=2*high(T*T,3*(T*T-j*j))
        m=min(w1,w2)
        q+=m
        # For a private winner, refine by the mate frame angle.
        w3=0
        for h,a in enumerate(tails):
            z1,z2=j*j*(H-h-1),(T*T-j*j)*(H+h+1)
            z3,z4=j*j*h,(T*T-j*j)*(2*H-h)
            if z1>z2 or z3>z4:continue
            w3=max(w3,high(z1,z2)+high(z3,z4)-a)
        p+=min(m,w3)
    return [(-(-v*10**7//(4*N*T)),v)for v in [p,q]]

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    private,shared=sectors(500,512,128)
    print("Private",private,"shared",shared)
    assert private[0]<=180000 and shared[0]<=260000
