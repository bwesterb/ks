"""Directed arithmetic for 077. No graph input or external packages."""
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import S, cos, f, fp, pi, sin, sqrt

DEG = pi/180


@cache
def basic(n):
    return n*f(pi/(2*n))


def setup():
    lim = 9-30+34*basic(2)+26*basic(3)
    lim.check("slack at 73", 1366327, 1366329)
    gain = basic(3)-basic(2)
    gain.check("gain", 2623966, 2623967)
    (basic(2)-gain-basic(1)).check("one gap", 12928420, 12928421)
    (basic(3)+gain-basic(4)).check("four gaps", 1723832, 1723834)
    for k in (2,3):
        u = 8*DEG
        assert (basic(k)-f(u)-(k-1)*f((pi/2-u)/(k-1))).lo*10**6 > 1367*S
    assert (104*cos(8*DEG) - 28*sin(8*DEG)).hi < 100*S
    assert (sin(32*DEG)/(1+cos(32*DEG))).lo*100 > 28*S
    assert 24*57 > 1367


# Input angles in units of 1/2^12 degrees.
N = 4096


@cache
def at(k):
    t = k*DEG/N
    s, c = sin(t), cos(t)
    return s/(1+c), c/s, 1/s


@cache
def base(g):
    return f(g*DEG), fp(g*DEG)


@cache
def price(i,g):
    v,m = base(g)
    return ((v + (i-g*N)*DEG*m/N - f(i*DEG/N))/4).lo


def minimum(a,b,g):
    return 0 if a <= g*N <= b else price(a if a>g*N else b,g)


def wedge(a,b):
    if a<=b:
        return 0
    u, cot, _ = at(a)
    w, _, csc = at(b)
    d = (u-w)/(cot+csc)
    assert d.lo > 0 and d.hi*100 < 4*S
    # Mean of (1+h)^2 is 1+2d/3+d^2/6. Use t^2 <= u^2.
    j = 2+2*d/3+d*d/6+u*u
    return ((u-w)*d/(4*pi*j*sqrt(j))).lo


def check(a,A,b,B):
    x = minimum(a,A,45)+minimum(b,B,30)
    if x*10**6 > 57*S:
        return 1
    # Every point of this triangle works for the entire rectangle.
    x += wedge(min(a,43*N,2*b),max(B,32*N))
    if x*10**6 > 57*S:
        return 1
    assert A-a >= 2 and B-b >= 2, (a,A,b,B,x/S)
    i,j = (a+A)//2,(b+B)//2
    return (check(a,i,b,j)+check(i,A,b,j)+
            check(a,i,j,B)+check(i,A,j,B))


def count():
    used = []
    for k in range(14):
        n = 26-2*k
        e = max(m for m in range(80) if 4*m*m-2*k*m <= k*k*(k-1))
        used.append(max(2*n,6*k-2*e))
    print("mixed comparisons",used)
    assert min(used)==24


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    setup()
    count()
    # Check the four outside strips by monotonicity of price.
    for i,g in [(36,45),(54,45),(19,30),(40,30)]:
        assert price(i*N,g)*10**6 > 57*S
    print("rectangles",check(36*N,54*N,19*N,40*N))
