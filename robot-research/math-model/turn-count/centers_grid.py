"""Directed angular samples for the shared-ray estimate of 057y."""
from three_samples import interval, pi, exact_f, S, N, samples
import sys

n = 128
q = 100
r = interval(1)

def hi(v):
    return -(-v.hi*q//S)

def lo(v):
    return v.lo*q//S

def main():
    _,_,_,x = samples()
    e = pi/(2*n)
    assert 2*N % n == 0
    print(n,q)
    correction = 10**6*e**2*(16*r/15+9*r*14/1000)/8
    print(hi(correction),-lo(4*10**6*r/3))
    print('interpolation units',hi(correction),'per',q,file=sys.stderr)
    for i in range(n+1):
        a = x[i*(2*N//n)]
        b = 10**6*exact_f(i*e)
        j = 385*(-77+210*a+35*a**2)/64
        print(lo(b),hi(b),hi(j),hi(385*r*35*(a-1)/8))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
