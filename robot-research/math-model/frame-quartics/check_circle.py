"""Check the circle certificates for the axial quartic using integers only."""
from functools import lru_cache
from itertools import product
from math import comb, isqrt

from fractions import Fraction
from pathlib import Path
import json


def check_pi():
    def atan(n):
        low = sum(Fraction((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(16))
        return low, low+Fraction(1,33*n**33)
    # Machin's identity and the alternating series.
    a,b = atan(5)
    c,d = atan(239)
    assert PI < (16*a-4*d)*S <= (16*b-4*c)*S < UP


S = 10**12
PI = 3141592653589  # rounded down, in units of 1/S
UP = PI + 1
# Coefficients of asin(z)/z as a power series in z**2, rounded up.
COEFF = tuple(1 + S*comb(2*j, j)//(4**j*(2*j+1)) for j in range(40))


def ceild(x, y):
    return -(-x//y)


@lru_cache(maxsize=65536)
def arc(p):
    """Lower bound for S*(pi/2 + asin(p/S)), 0 <= p <= S."""
    assert 0 <= p <= S
    # pi - 2*asin(sqrt((1-p/S)/2)). The omitted part of asin(z)/z
    # is bounded by sum_{j>=40} 2**(-j) < 2/S.
    z = isqrt((S-p)*S//2) + 1
    v = 0
    for a in reversed(COEFF):
        v = a + ceild(v*(S-p), 2*S)
    return PI - 2*ceild((v+2)*z, S)


@lru_cache(maxsize=64)
def check_grid(cut, count):
    """For each cell pair give the four lower bounds from one tangent."""
    assert 0 <= cut <= 99 and count > 0
    lo = cut*S//100
    hi = min(142*S//100, 100*S//cut) if cut else 142*S//100
    # Exact nodes in units of 1/S have numerator nodes[i] and
    # common denominator den, including the upper endpoint 100/cut.
    if cut and cut*142 > 10000:
        u,v = 100*S,cut
    else:
        u,v = 142*S,100
    den = v*count
    nodes = [(count-i)*lo*v+i*u for i in range(count+1)]
    assert nodes[-1]//den == hi
    out = []
    for i in range(count):
        for j in range(i,count):
            x = nodes[i]*nodes[j]
            d = S*den*den
            if x > S*d:
                break
            mid = (nodes[i]+nodes[i+1])*(nodes[j]+nodes[j+1])//(4*d)
            k = min(mid, (S*d+x)//(2*d), S-100000)
            a = arc(k)
            root = isqrt(S*S-k*k)
            def value(t):
                # delta'(k/S) = S/sqrt(S**2-k**2)
                b = t//d-k
                return a + (b*S//(root+int(b>=0)))
            out.append((i,j,tuple(value(nodes[h]*nodes[l])
                        for h in (i,i+1) for l in (j,j+1))))
    return nodes,den,out


class Rule:
    def __init__(self, cut, weight, heights):
        assert type(cut) is int and type(weight) is int and weight > 0
        assert all(type(a) is int and 0 <= a*10000 <= PI for a in heights)
        assert sorted(heights) == heights
        self.w = weight
        self.val = [x*10000 for x in heights]
        self.count = len(heights)-1
        nodes,den,tests = check_grid(cut,self.count)
        self.lo = nodes[0]//den
        self.hi = nodes[-1]//den
        self.den = den
        self.step = nodes[1]-nodes[0]
        for i,j,bounds in tests:
            for n,(h,l) in enumerate(product((i,i+1),(j,j+1))):
                assert self.val[h]+self.val[l] <= bounds[n], (cut,i,j,n, self.val[h]+self.val[l]-bounds[n])

    def f(self,t):
        """Linear interpolation rounded down, clamped to endpoints."""
        a = (t-self.lo)*self.den
        if a <= 0:
            return self.val[0]
        i,r = divmod(a,self.step)
        if i >= self.count:
            return self.val[-1]
        return self.val[i]+(self.val[i+1]-self.val[i])*r//self.step


MARKS = tuple(product((0,1), repeat=3))


def test(box, rules, target, spread):
    """Use units of S for the three coordinates t=sqrt(x/(1-x))."""
    width = 300_000_000 if spread else 0
    ratio = 3117 if spread else 3100
    (a,b,c),(A,B,C) = box
    ab,bc,ac = arc(a*b//S),arc(b*c//S),arc(a*c//S)
    loss = u = v = w = 0
    rest = [0]*8
    for r in rules:
        if c > r.hi+width:
            # fixed selection of just the largest slot throughout
            continue
        lo,weight,f = r.lo,r.w,r.f
        # In 101d both cutoffs can move to the right by up to width/S.
        last = lo+width if lo else 0
        t,j,k = f(a),f(b),f(c)
        T,J,K = f(A)+1,f(B)+1,f(C)+1
        # Possible active slots form a suffix. Each tuple holds
        # 12 times the loss and the three overlap credits.
        choices = []
        if A >= lo:
            x,y,z = max(0,ab-T-J),max(0,ac-T-K),max(0,bc-J-K)
            choices.append((12*(UP-t-j-k),5*min(x,y),5*min(x,z),5*min(y,z)))
        if a < last and lo <= B:
            g = 5*max(0,bc-J-K)
            choices.append((12*(UP-j-k),0,g,g))
        if b < last and lo <= C:
            choices.append((12*(UP-k),0,0,6*max(0,PI-K)))
        if c < last:
            choices.append((12*UP,0,0,0))
        assert choices
        if C > r.hi:
            choices.append((0,0,0,0))
        if len(choices)==1:
            L,U,V,W = choices[0]
            loss += weight*L
            u += weight*U
            v += weight*V
            w += weight*W
        else:
            for i,(l,m,n) in enumerate(MARKS):
                rest[i] += weight*max(L-l*U-m*V-n*W for L,U,V,W in choices)
    # A triangle with h shared slots contributes 3-h/2 distinct rays.
    return all(ratio*(loss+rest[i]-u*l-v*m-w*n) < 100*target*(6-l-m-n)
               for i,(l,m,n) in enumerate(MARKS))


def cell(b,B,h,H,spread):
    # b <= middle squared height <= B, h <= quartic sum <= H.
    # (largest - smallest)**2 = 2K - 1 + 2y - 3y**2 at middle height y.
    if 3*b <= S <= 3*B:
        peak = ceild(S*S,3)
    else:
        peak = max(b*(2*S-3*b),B*(2*S-3*B))
    top = (2*H-S)*S + peak
    if top < max(0,3*b-S,S-3*B)**2:
        return None
    bot = (2*h-S)*S + min(b*(2*S-3*b),B*(2*S-3*B))
    d,D = isqrt(max(0,bot)),isqrt(top)+1
    a,A = max(0,(S-B-D)//2),min(B,ceild(S-b-d,2))
    c,C = max(b,(S-B+d)//2),min(667*S//1000 if spread else ceild(2*S,3),ceild(S-b+D,2))
    if a>A or c>C:
        return None
    def t(x):
        return isqrt(S*S*x//(S-x))
    return (t(a),t(b),t(c)),(t(A)+1,t(B)+1,t(C)+1)


def verify_slab(data,spread=False):
    low,high,table=data
    assert type(low) is int and type(high) is int and low < high
    rules = [Rule(*r) for r in table]
    assert rules
    target = 6*PI*sum(r.w for r in rules)
    if spread:
        lipschitz = sum(
            Fraction(r.w*r.den, r.step)*max(b-a for a,b in zip(r.val,r.val[1:]))
            for r in rules)
        assert lipschitz <= 34*sum(r.w for r in rules)
        stack=[(S//7,51*S//100,low*(S//10000),high*(S//10000)+1000)]
    else:
        stack=[(S//6,S//2,low*(S//10000),high*(S//10000))]
    visits=0
    while stack:
        b,B,h,H = stack.pop()
        visits+=1
        box=cell(b,B,h,H,spread)
        if box is None or test(box,rules,target,spread):
            continue
        assert max(B-b,H-h)>1,(visits,b,B,h,H)
        if B-b >= H-h:
            t=(b+B)//2
            stack.extend(((b,t,h,H),(t,B,h,H)))
        else:
            t=(h+H)//2
            stack.extend(((b,B,h,t),(b,B,t,H)))
    return visits


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from sys import argv
    assert argv[1:] in ([],["spread"])
    spread = len(argv) == 2
    check_pi()
    data = json.loads(Path(__file__).with_name("circle_rules.json").read_text())
    if spread:
        assert data[9][1] == data[10][0] == 4925
        data[9][1] = data[10][0] = 4929
    assert data and 3*data[0][0] <= 10000 and data[-1][1] >= 5000
    assert all(x[1] == y[0] for x,y in zip(data,data[1:]))
    visits=0
    for row in data:
        count=verify_slab(row,spread)
        print(*row[:2], "rules", len(row[2]), "boxes", count)
        visits+=count
    print("verified",len(data),"intervals and",visits,"boxes")


if __name__ == "__main__":
    main()
