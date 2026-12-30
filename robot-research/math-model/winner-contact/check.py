"""A simultaneous-winner bound for disjoint bases in 044. Standard Python."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import enclosures as e

# Values at scale S, angles at scale S per pi/4. The coordinates and
# their products in the dyadic subdivision are exact at that scale.
S = 1 << 64
P = 3141592653590*S//10**12
p = 3141592653589*S//10**12
assert p*e.S <= e.pi.lo*S <= e.pi.hi*S <= P*e.S
G = 24135*S//10**6
K = 956835  # hundred-millionths, upper bound on the sharp coefficient


def up(a,b):
    return -(-a//b)


@lru_cache(None)
def cos(t):
    """Lower and upper cos(t*pi/(4*S)), only for dyadic arguments."""
    assert 0 <= t <= 4*S
    if t == 0:
        return S,S
    if t == 2*S:
        return 0,0
    if t > 2*S:
        a,b = cos(4*S-t)
        return -b,-a
    a,b = cos(2*t)
    return isqrt((S+a)*S//2), min(S,1+isqrt((S+b)*S//2))


def sin(t):
    return cos(2*S-t)


def sinc(t):
    """Upper bound for sinc at an angle in [0,pi/2]."""
    return min(S,up(4*S*S*sin(t)[1],p*t)) if t else S


@lru_cache(None)
def point(t):
    # sin and cos, half-angle tangent, half-angle cosine upper.
    a,b = sin(t)
    c,d = cos(t)
    assert t%2 == 0
    return a,b,c,d,a*S//(S+d),up(b*S,S+c),cos(t//2)[1]


def wedge(a0,a1,b0,b1,m0,m1,d0,d1):
    """Lower bound on the loss divided by d^2 for theta >= phi.
    theta in [a0,a1], phi in [b0,b1], and (theta-phi)/d in [m0,m1]."""
    if m0 == 0 or b0 == 0:
        return 0
    st,_,_,_,_,_,ct2 = point(a0)
    _,St,ct,_,_,A,_ = point(a1)
    sf,_,_,Cf,b,_,cf2 = point(b0)
    _,Sf,cf,_,_,B,_ = point(b1)
    # Delta/d from the difference of two half-angle tangents.
    # sinc(u) >= 1-u^2/6 for 0 <= u <= pi/4.
    u = up(P*m1*d1,8*S*S)
    L = m0*(S-u*u//(6*S)-1)*S//(2*ct2*cf2)
    if L <= 0 or sf <= 0 or st <= 0:
        return 0
    # Lower bound R on h / Delta from the two sloping sides.
    R = st*sf*S//(S*sf+st*Cf)
    diff = S*Sf-ct*cf
    if diff > 0 and A>b:
        R = min(R, ((S-St)*S+b*ct)*S*Sf//((A-b)*diff))
    if R <= 0:
        return 0
    # The apex is (z,h), where z=b+h*cot(phi).
    # Upper z by b+(a-b)*sin(theta)*cos(phi)/(sin(phi)+sin(theta)*cos(phi)).
    V = up(St*Cf*S,S*sf+St*Cf)
    Z = min(A,B+up(max(0,A-b)*V,S))
    H = d0*L*R//(S*S)
    assert 0 <= H <= S
    avg = 2*S+up(-4*S*H+H*H+A*A+B*B+Z*Z+A*B+A*Z+B*Z,6*S)
    upper = isqrt(avg*S)+1
    return L*L*R*S//(4*P*avg*upper)

def prove(d0,r0,w):
    # d in [d0,d1], e=r*d. Factor out d^2.
    d1,r1 = d0+w,r0+w
    assert (d0*r0) % S == (d1*r1) % S == 0
    e0,e1 = d0*r0//S,d1*r1//S
    def initial(x):
        return G-up(4*K*sinc(2*x)**2,10**8*S)
    a = initial(d0)
    b = initial(e0)
    value = a+b*(r1 if b < 0 else r0)**2//(S*S)
    if value >= 0:
        return True
    D = S+d0,S+d1
    d = S-d1,S-d0
    E = S+e0,S+e1
    e = S-e1,S-e0
    for X,Y,lo,hi in [(D,e,S+r0,S+r1),(E,d,S+r0,S+r1),
                      (D,E,S-r1,S-r0),(e,d,S-r1,S-r0)]:
        value += wedge(*X,*Y,lo,hi,d0,d1)
        if value >= 0:
            return True
    return False


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    t = e.pi/4
    g = e.sin(t/2)/(2*e.pi*e.sqrt((1+e.cos(t/2)**2)**3))
    assert g.lo*S > G*e.S
    A = 2*e.f(t)-e.f(2*t)
    assert 15552386*e.S < A.lo*10**9 <= A.hi*10**9 < 15552387*e.S
    stack = [(0,0,S)]
    leaves,narrow = 0,S
    while stack:
        d,r,w = stack.pop()
        if d+w <= S//8: continue
        if prove(d,r,w):
            leaves += 1
            narrow = min(narrow,w)
            continue
        if w <= S >> 24:
            raise RuntimeError(f'unresolved box at {d/S}, {r/S}')
        w //= 2
        for i in [0,w]:
            for j in [0,w]:
                stack.append((d+i,r+j,w))
    print('K',K,'leaves',leaves,'maximum depth',(S//narrow).bit_length()-1)


if __name__ == '__main__':
    main()
