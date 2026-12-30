"""Upper enclosures using the functions from 011. No extra dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'twelve-bases'))
from check import G, S

scale = 10**8

@lru_cache(None)
def shared(k, m):
    if not m:
        return 0
    q = 2*k
    x = ((q+m)*G(Q(q,q+m))-q*G(1))/2
    return (x.hi*scale+S-1)//S

A, B = 1555240, 262400
assert (G(Q(1,2))-G(1)/2).hi*scale < S*A
assert ((3*G(Q(1,3))-2*G(Q(1,2)))/2).hi*scale < S*B

def private(n,d):
    assert d>=0
    return A*min(2*n,d)+B*max(0,d-2*n)

def report(name,cases):
    value,m,t = max(cases)
    assert value < scale
    print(name, value, 'in units of 1e-8, at',m,t)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for k in (4,5):
        l = 11-k
        report(f'{k} and loose',(
            (shared(k,m)+private(2*k,s)+private(3*l,l*(l-1)+s+m),m,0)
            for m in range(l+1) for s in [3*(l-m)]))
    report('4 and 2 disjoint',(
        (shared(4,m)+shared(2,t)+private(8,s)+private(19,40+s+m-t),m,t)
        for m in range(8) for t in range(10) for s in [3*(7-m)]))
    report('4 and 2 adjacent',(
        (shared(4,m+1)+shared(2,t+1)+private(7,s)+private(20,42+s+m-t),m,t)
        for m in range(7) for t in range(7-m) for s in [3*(6-m)-t]))
