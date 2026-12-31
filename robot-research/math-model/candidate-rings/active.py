"""Directed bounds for 057s. No third-party modules."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, interval, sqrt, cos, sin, asin, pi


def prices(a,theta,expected):
    a = interval(a)/1000
    theta = pi*theta/1000
    r = sqrt(1-a*a)
    q = pi/2

    def J(d):
        t = sin(d/2)
        return (2*asin(t/r)-2*a*asin(a*t/(r*cos(d/2)))-a*d)/pi

    assert (a/r-cos(theta/2)).lo>0
    A = 2*J(q/2)-J(q)
    B = 3*J(q/3)-2*J(q/2)
    L = 1-(a+r)/sqrt(2)
    h0 = 2-3*a-2*J(q)
    G = 2*(h0-J(q))
    H = h0-J(pi-theta)
    assert 0<B.lo and 3*B.hi<A.lo and H.hi<L.lo
    values = tuple(-(-v.hi*10**6//S) for v in (A,B,L,H,G))
    assert values==expected
    print('Upper millionths',values)
    return A,B,L,G


def lower(P,T,N,bad=0):
    A,B,L,G = P
    bound = (2-6*T*A-(2*N-6*T)*B-bad*G)/L
    print('Bases',T,'contacts after savings',N,'bad triples',bad,
          'lower thousandths',bound.lo*1000//S)
    return -(-bound.lo//S)


def run():
    P = prices(530,571,(19470,2630,25609,17346,10325))
    assert lower(P,11,47)==26
    assert lower(P,11,45,1)==26
    assert lower(P,11,55)==24
    Q = prices(513,593,(17893,2431,30282,29773,18620))
    for T,N,required in [(12,52,21),(13,61,17),(14,71,12),
                         (15,81,8),(16,92,3)]:
        assert lower(Q,T,N)==required


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
