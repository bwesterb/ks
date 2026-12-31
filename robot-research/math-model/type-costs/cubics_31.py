"""Directed angular checks for 057p. Run with Python 3 and a C++17 compiler."""
from fractions import Fraction as F
from math import factorial, isqrt
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from two_cubics import N, K, J, UNIT, angles, miss

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'zero-arcs'))
import check


def margin():
    check.check_pi()
    path = check.HERE/'arcs5.txt'
    L, B, C, P = check.check(path)
    n, rows, Q = check.certificate(path)
    assert n < 200
    u = [sum(w[i] for e,p,w in rows) for i in range(n+1)]
    g = max([0]+[n*(B-u[i]-u[n-1-i]+Q[i,n-1-i]) for i in range(n)])
    print('Slope', g)
    for b in (7, 8):
        assert 200*((8-b)*L+b*B-26*C-7*P) > b*g


def table():
    """Same cosine bounds as three_sectors. C++ reads in increasing order."""
    assert N == 8192
    up, lo = [], []
    for j in range(N+1):
        a,b = [F(j*p, 2*N*10**10) for p in (31415926535,31415926536)]
        lower = sum((-b*b)**k/factorial(2*k) for k in range(10))
        upper = sum((-a*a)**k/factorial(2*k) for k in range(9))
        x,y = max(0,lower)**2,upper**2
        up.append(-(-y.numerator*10**14//y.denominator))
        lo.append(x.numerator*10**14//x.denominator)
    return ' '.join(map(str, up[::-1]+lo[::-1]))+'\n'


def tails(high, low):
    W,H = 10000,2048
    offsets = [low(H,H+h)+low(H,2*H-h-1) for h in range(H//2)]
    values = []
    for j in range(708*W//K,W):
        ht = W*W-j*j
        if 3*ht<W*W:
            break
        w2 = 2*high(W*W,3*ht)
        w3 = 0
        for h,a in enumerate(offsets):
            z1,z2 = j*j*(H-h-1),ht*(H+h+1)
            z3,z4 = j*j*h,ht*(2*H-h)
            if z1 <= z2 and z3 <= z4:
                w3 = max(w3,high(z1,z2)+high(z3,z4)-a)
        values.append(min(w2,w3))
    return {t:J.ceil(sum(values[(t-708)*W//K:])*UNIT,2*N*W)
            for t in (708,720,740,750,755)}


def moments(tail, high, low):
    assert 4*199*68**2 < 1970**2
    grid = range(0,240,5)
    cuts = (708,720,740,750)
    deficits = {(c,t):miss(c,5,t,high,low) for c in grid for t in cuts}
    worst = {1:0,3:0,4:0}
    for c in grid:
        for d in range(c,240,5):
            for k in worst:
                h = max(68000 if k == 4 else 17400,isqrt((c*c+d*d)*10**6//4))
                value = min(t*UNIT//K - 2*UNIT//3 - 410*h//100
                            + deficits[c,t] + deficits[d,t] + k*tail[t]
                            for t in cuts)
                worst[k] = max(worst[k],value)
    print("Cubic moment", worst)
    assert worst == {1:656671, 3:787087, 4:828409}


def run():
    margin()
    high, low = angles(N)
    tail = tails(high,low)
    print('Horizontal tails', tail)
    assert tail == {708:136322,720:110597,740:73496,750:57246,755:49743}
    moments(tail,high,low)
    with tempfile.TemporaryDirectory() as work:
        program = Path(work)/'polar'
        subprocess.run([os.environ.get('CXX','g++'), '-O3','-std=c++17',
                        HERE/'cubics_31.cpp', '-o', program], check=True)
        out = subprocess.check_output([program], input=table(), text=True)
    print(out,end='')
    assert out.splitlines() == ['Polar rectangles 9981',
                                '0 9605 639183', '1 9173 550322',
                                '2 9816 859851', '3 9338 859999']


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
