"""062i. Two holes on thirty covered rays with seventy perpendicular pairs."""
from pathlib import Path
import os
import subprocess as sp
import tempfile

import extra_pairs
import two_holes

UNIT = 10**6
HERE = Path(__file__).resolve().parent


def new_integral():
    # Bound the distance between two possible changes in one circle.
    # Tangents have denominator 2^26. Numerator bound is sqrt(2*46^2+6^2)/100.
    lo, _ = list(two_holes.tangents())[19*8]
    assert (2*46**2+6**2)*(100*2**26)**2 < (lo*97*197)**2
    assert 3819718*3141592653589794 < 12*10**21
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'relabel'
        sp.run([os.environ.get('CXX','c++'), '-O3', '-std=c++20',
                HERE/'relabel.cpp', '-o',exe],check=True)
        sp.run([exe,'12'],check=True)


def old_limits():
    assert 303963551 * 3141592653589793**2 > 3*10**39
    t = list(two_holes.tangents())
    data = ' '.join(map(str,(t[80][1],*t[120],*t[240])))+'\n'
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'restore_upper'
        sp.run([os.environ.get('CXX','c++'), '-O3', '-std=c++20',
                HERE/'restore_upper.cpp', '-o',exe],check=True)
        sp.run([exe],input=data,text=True,check=True)


def reserve(j):
    # A short gap can cost one change and up to two old restorations.
    return (155*(j < 19*16) + 560*(j < 10*16))*UNIT


def proof(q, f):
    a,b = 2*q[720],3*q[480]
    first = 40*a+20*b
    assert first == 3018702128740
    assert 2*a-b-q[1440] >= 16155*UNIT
    assert 2*b-a-4*q[360] >= 3776*UNIT
    assert 3*b-2*a-5*q[288] >= 8558*UNIT
    assert a-q[16*19]-q[16*71] >= (310 + 8*280 + 2*715)*UNIT
    assert 37*310 + 16155 >= 18980
    assert 40*310 + min(2*3776,8558) >= 18980

    assert (f[360][120],f[360][240]) == (339808,298063)
    extra_pairs.angles(q,f,reserve)
    scores = []
    for e in (0,6,7):
        row = []
        for h in range(11):
            p = 20-2*h-(e-4 if e else 0)
            if p < 0:
                continue
            k = p+h+(e != 0)
            assert k >= 8
            bound = (11*k*k+469*k-250)//312
            m = max(0,4*p+6*h-2*bound)
            z = max(0,m-2*p,6*h-h*(h-1)//2-k)
            row.append(410*p + 140*m + 412*z + 3776*(e != 0) - 276*min(e,p))
        print('Exception degree',e,'least',min(row),'at h',row.index(min(row)))
        scores.append(min(row))
    assert min(scores) == 6580
    mean = first - (40*310 + min(scores))*UNIT
    assert mean < 3*10**12
    print('Mean in trillionths',mean)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    new_integral()
    old_limits()
    two_holes.run(proof)
