"""Bounds for the two averages in 045. Pure Python with directed rounding."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, cos, f, interval, pi, sqrt

N = 256
q = pi/2
step = q/N
a = 1/sqrt(3)
h0 = (2-sqrt(3))/3
slope = 1/(pi*sqrt(2))


def make_h():
    # Trapezoidal lower and midpoint upper bounds on [i q/(2N),q].
    y = [sqrt(1-1/(3*cos(step*i/8)**2))-a for i in range(4*N+1)]
    H = [interval(0)]*(4*N+1)
    for i in reversed(range(2*N)):
        low = (y[2*i]+y[2*i+2])/2
        high = y[2*i+1]
        H[i] = H[i+1]+I(low.lo, high.hi)/(4*N)
    assert H[0].lo <= h0.lo <= h0.hi <= H[0].hi
    return H


def bound(name, value, count):
    target = 1463*min(2, count)+1341*max(0, count-2)
    assert value.hi*100000 <= target*S
    print(name, 'upper in units of 1e-8', -(-value.hi*10**8//S),
          'allowed', target*1000)


def main():
    H = make_h()
    for m in (1, 2, 3):
        W = (m+1)*f(q/(m+1))-interval(1)/3
        bound(f'one quarter, {m}', (5*W+m*h0-2*H[N])/7, m)
    increment = (5*(5*f(q/5)-4*f(q/4))+h0)/7
    assert increment.hi*100000 <= 1341*S

    # T at i q/N, using a directed lower bound for D.
    T = []
    for i in range(2*N+1):
        s = step*i
        D = 2*H[i]-H[2*i]
        T.append((10*f(s/2)-5*s*slope-D).hi)
    # T is negative, so represent the maximum by its upper endpoint.
    single = I(max(T), max(T))+step**2/16
    both = max(x+y for x, y in zip(T, reversed(T)))
    pair = I(both, both)+step**2/8
    b = 5*(1/sqrt(2)-interval(2)/3)
    bound('two quarters, 2', (b+2*h0+pair)/7, 2)
    bound('two quarters, 3', (b+3*h0+2*single)/7, 3)
    assert h0.hi*100000 <= 7*1276*S
    assert 68*1463 < 100000


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
