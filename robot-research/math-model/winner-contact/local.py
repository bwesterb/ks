"""Taylor coefficients close to the simultaneous equality case of 044."""
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, interval, sqrt, cos, sin, pi


class Jet:
    """Intervals for f, f', f''/2 with respect to the larger deviation."""
    def __init__(self,a,b=0,c=0):
        self.a,self.b,self.c = map(interval,(a,b,c))

    def __add__(x,y):
        if not isinstance(y,Jet):
            y = Jet(y)
        return Jet(x.a+y.a,x.b+y.b,x.c+y.c)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.a,-x.b,-x.c)

    def __sub__(x,y):
        return x + (-y)

    def __rsub__(x,y):
        return (-x) + y

    def __mul__(x,y):
        if not isinstance(y,Jet):
            return Jet(x.a*y,x.b*y,x.c*y)
        return Jet(x.a*y.a,x.b*y.a+x.a*y.b,x.c*y.a+x.b*y.b+x.a*y.c)

    __rmul__ = __mul__

    def __truediv__(x,y):
        if not isinstance(y,Jet):
            return x*(interval(1)/y)
        a = x.a/y.a
        b = (x.b-a*y.b)/y.a
        return Jet(a,b,(x.c-a*y.c-b*y.b)/y.a)


def root(x):
    a = sqrt(x.a)
    b = x.b/(2*a)
    return Jet(a,b,(x.c-b*b)/(2*a))


def angle(x):
    assert x.c.lo == x.c.hi == 0
    # In the open first quadrant. Use monotonicity on the input interval.
    assert 0 < x.a.lo <= x.a.hi < pi.lo//2
    lo,hi = I(x.a.lo,x.a.lo),I(x.a.hi,x.a.hi)
    s = I(sin(lo).lo,sin(hi).hi)
    c = I(cos(hi).lo,cos(lo).hi)
    u = Jet(s,c*x.b,-s*x.b*x.b/2)
    v = Jet(c,-s*x.b,-c*x.b*x.b/2)
    return u,v,u/(1+v),root((1+v)/2)


def sinc(x):
    assert -S <= 5*x.a.lo <= 5*x.a.hi <= S
    assert -2*S <= x.b.lo <= x.b.hi <= 2*S
    assert x.c.lo == x.c.hi == 0
    a = Jet(0)
    y = -x*x
    for j in reversed(range(8)):
        a = a*y + interval(1)/factorial(2*j+1)
    # Twice the first omitted absolute term, allowing the two derivatives.
    assert 8*16*16*10**16 < 5**14*factorial(17)
    err = I(-S,S)/10**16
    return a+Jet(err,err,err)


Q = pi/4
U = sqrt(2)-1
C = (1+U*U)/2
G = sin(Q/2)/(2*pi*sqrt((1+cos(Q/2)**2)**3))
K = (G+C*C*U/(pi*sqrt((2+U*U)**3)))/4


def square(x):
    return x*x


def test(d,r):
    # d=e_max, r=e_min/e_max. This is the normalized excess.
    D = Jet(d,1)
    value = Jet(G*(1+r*r))-(
        square(sinc(2*D))+square(sinc(D*(2*r)))*(r*r))*(4*K)
    rows = {i:angle(D*i+Q) for i in [1,-1]}
    rows[2] = angle(D*r+Q)
    rows[-2] = angle(D*(-r)+Q)
    for i,j,m in [(1,2,1-r),(-2,-1,1-r),(1,-2,1+r),(2,-1,1+r)]:
        st,ct,a,c = rows[i]
        sf,cf,b,f = rows[j]
        L = sinc(D*(m/2))*(m/2)/(c*f)
        R = st*sf/(sf+st*cf)
        h = D*L*R
        z = b+h*cf/sf
        # The second sloping side does not cut this triangle.
        if (1-st+z*ct-h).a.lo < 0:
            return False
        avg = 2+(h*h-4*h+a*a+b*b+z*z+a*b+a*z+b*z)/6
        if avg.a.lo <= 0:
            return False
        value += L*L*R/(avg*root(avg)*(4*pi))
    return value.c.lo > 0


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert 956834*S < K.lo*10**8 <= K.hi*10**8 < 956835*S
    stack = [(0,0,1)]
    count,depth = 0,1
    while stack:
        i,j,n = stack.pop()
        if test(I(i*S,(i+1)*S)*Q/(8*n),I(j*S,(j+1)*S)/n):
            count += 1
            depth = max(depth,n)
            continue
        if n >= 1024:
            raise RuntimeError(f'unresolved {i} {j} {n}')
        for a in [0,1]:
            for b in [0,1]:
                stack.append((2*i+a,2*j+b,2*n))
    print('local leaves',count,'maximum depth',depth.bit_length()-1)


if __name__ == '__main__':
    main()
