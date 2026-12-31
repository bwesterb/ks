"""Directed angular samples and quarter bounds for 057x."""
from turn_samples import I, N, Q, S, interval, lower, pi, samples, step, upper
from enclosures import f as exact_f
import sys

r = interval(1)
mu = 385

def end(z):
    return ((-77+105*z)*mu/64 + 1450*z + 2090*z**2 - 6240*z**3 + 5690*z**4)

def check_quarters(fs,xs):
    # Dynamic programming over ordered marks at pitch pi/2048.
    n = 1024
    g = 2*N//n
    assert g*n == 2*N
    f = [10**6*fs[i*g].hi for i in range(n+1)]
    E = [end(xs[i*g]).hi for i in range(n+1)]
    correction = 2*10**6*((step*g)**2).hi
    def report(name,value,cap):
        hi = value-10**6*S//3+correction
        print(name,-(-hi//S),file=sys.stderr)
        assert hi <= cap*S
    best = [f[i]+E[i] for i in range(n+1)]
    for count,cap in enumerate((15100,18780,22300),1):
        if count>1:
            best = [E[i]+max(best[j]+f[i-j] for j in range(i+1)) for i in range(n+1)]
        report('quarter '+str(count),max(best[i]+f[n-i] for i in range(n+1)),cap)
    report('one duplicate',max(f[i]+f[n-i]+2*E[i] for i in range(n+1)),14700)
    inc = 10**6*(2*fs[N//2]-exact_f(pi/4))+end(r)
    assert inc.hi <= 5000*S
    assert end(r).hi <= 3159*S

def main():
    c,f,_,x = samples()
    check_quarters(f,x)
    assert 113*pi.hi < 355*S
    assert (step**2).hi*Q < 90*S
    print(N,Q)
    for i in range(2*N+1):
        s,co = c[8*N-4*i],c[4*i]
        t = c[8*N-2*i]/c[2*i]
        assert min(s.lo,co.lo,t.lo,x[i].lo) >= 0
        print(lower(s),upper(s),lower(co),upper(co),lower(t),upper(t),
              lower(x[i]),upper(x[i]),upper(f[i]+f[2*N-i]-r/3),upper(f[i]))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
