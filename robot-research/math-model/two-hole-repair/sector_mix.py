"""Check a finite mixture of rotating sectors. Uses only integer arithmetic."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path

N = 64
S = 10**14
DEN = 10**11
GOAL = Q(4327,5000)
H = Q(1,16)


def lower_exp(x):
    # For -9 <= x <= 9 the alternating tail at negative x is decreasing.
    return sum((x**j/factorial(j) for j in range(64)), start=Q(0))


def tangent(i, step):
    # Midpoint of [-(i+1)step, -i*step]. Bound both endpoint values of
    # the tangent to Q(t) = 1/2 + asin(exp t)/pi from below.
    v = -(2*i+1)*step/2
    assert -9 <= v < 0
    low = lower_exp(v)
    high = low + v**64/factorial(64)
    x = int(S*low)
    y = int(S*high)+1
    assert 0 < x <= y < S
    # Lower bound S*asin(x/S) by the power series rounded down.
    term = x
    a = term
    for j in range(1,512):
        term = term*(2*j-1)**2*x*x // (2*j*(2*j+1)*S*S)
        a += term
    # S*exp(v)/sqrt(1-exp(2v)), in both directions.
    lo = isqrt(S*S*x*x // (S*S-x*x))
    hi = 1+isqrt(S*S*y*y // (S*S-y*y))
    assert a-step*hi/2 > 0
    return tuple(Q(1,2)+z*113/(355*S) for z in (a-step*hi/2,a+step*lo/2))


def knots(n=N, step=H):
    # Q(-i*step) is bounded by the value obtained from either incident
    # midpoint tangent. Taking the lesser makes interpolation safe.
    q = [Q(1)]*(2*n+1)
    for i in range(2*n):
        left,right = tangent(i, step)
        q[i+1] = min(q[i+1],left)
        q[i] = min(q[i],right)
    return [int(S*v) for v in q]


def verify(path):
    with open(path) as f:
        n,den,p = map(int,next(f).split())
        rows = [list(map(int,l.split())) for l in f]
    assert n == N == len(rows) and den == DEN and p >= 0
    total = p + sum(row[0] for row in rows)
    lower = [Q(p,4)]*(2*N+2)
    q = knots()
    pairs = 0
    for i,row in enumerate(rows,1):
        mass,*a = row
        assert mass >= 0 and len(a) == 2*i+1
        assert all(0 <= v <= mass for v in a)
        for t in range(-i,i+1):
            for u in range(t,1-t):
                pairs += 1
                assert (a[t+i]+a[u+i])*S <= mass*q[-t-u], (i,t,u)
        for t in range(-i+1,N+2):
            lower[t+N] += a[t+i] if t <= i else mass
    margins = []
    for t,b in zip(range(-N,N+2), lower):
        z = Q(1) if t > N else 1/(1+lower_exp(-2*t*H))
        if 0 <= t <= N:
            z += H*H/16
        margins.append(b/(total*z))
    print("Mass, pairs, floor of minimum ratio in millionths",
          total, pairs, int(10**6*min(margins)))
    assert min(margins) > GOAL


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions")
    verify(Path(__file__).with_name("sector_lengths.txt"))
