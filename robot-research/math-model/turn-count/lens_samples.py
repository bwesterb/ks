"""Directed samples for 057z. Standard Python 3."""
import turn_samples as base
from turn_samples import I, S, Q, interval, lower, pi, sqrt, upper

M = 2048
N = 2*M
quarter = pi/2
base.N = M
base.step = step = quarter/N
one = interval(1)
rad = one*13/80
cosr = sqrt(1-rad**2)
H = 8192

def lenses():
    # z=sin(T/2), c=cos(T/2).
    denom = 10000
    for i in range(denom//5):
        z = I(i*S//denom,(i+1)*S//denom)
        g = 70*z**2*(1-z**2)*(1-2*z**2)**2
        if g.lo >= 2*S:
            continue
        c = sqrt(1-z**2)
        x = sqrt(2*one/3)*(cosr/rad)*(z/c)
        assert x.hi < S
        area = 16*rad**2*c*sqrt((1-x)**3*(1+x))/(3*pi)
        assert 85*area.lo+g.lo >= 2*S

def slots(c):
    # Coarsen t only after enclosures have been formed.
    # c[4i]=cos(i step). Each predicate below holds on an
    # initial interval in exact trigonometric values.
    low = 1/sqrt(3)
    high = 1/sqrt(2)
    k = sqrt(3)*cosr
    width = high-low
    print(H, -(-width.hi*10**9//S))
    def last(pred):
        lo,hi=0,M+1
        while hi-lo>1:
            i = (hi+lo)//2
            if pred(i):
                lo=i
            else:
                hi=i
        return lo
    for i in range(H):
        t0=low+i*width/H
        t1=low+(i+1)*width/H
        v=t1/sqrt(1-t1**2)
        h=last(lambda j: c[4*j].lo>=v.hi)
        y=(k-t1)/sqrt(2*(1-t0**2))
        a=last(lambda j: c[4*(M-j)].hi<=y.lo)
        cutoff=max(a,h)
        u=1/sqrt(2*(1-t1**2))
        r=last(lambda j: c[4*j].lo>=u.hi)
        s=last(lambda j: (sqrt(2)*c[4*j]-c[4*(N-j)]).lo>=v.hi)
        print(cutoff,min(h,r),min(h,s))

def main():
    assert (8*498*85*(1-cosr)).hi < 3*1510*S
    assert (1/sqrt(3)*cosr+sqrt(2*one/3)*rad).hi < (1/sqrt(2)).lo
    lenses()
    c,f,_,x=base.samples()
    assert 113*pi.hi<355*S
    assert (step**2).hi*Q < 20*S
    print(M,Q)
    for i in range(N+1):
        s,co = c[4*(N-i)],c[4*i]
        t=c[4*N-2*i]/c[2*i]
        assert min(s.lo,co.lo,t.lo,x[i].lo)>=0
        print(lower(s),upper(s),lower(co),upper(co),lower(t),upper(t),
              lower(x[i]),upper(x[i]),upper(f[i]+f[N-i]-one/3),upper(f[i]))
    slots(c)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
