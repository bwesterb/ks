"""Directed samples for 057v. See the accompanying note for the estimates."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, cos, f as exact_f, interval, pi, sin, sqrt

N = 1024
Q = 1 << 27
r = interval(1)
quarter = pi/2
step = quarter/(2*N)
a = 1/sqrt(3)
h0 = (2-sqrt(3))/3
lam = r*74/1000


def lower(v):
    return v.lo*Q//S


def upper(v):
    return -((-v.hi*Q)//S)


def samples():
    # c[k] = cos(k step/4)
    t = step/4
    x, y = r, interval(0)
    ss, cc = sin(t), cos(t)
    c = []
    for _ in range(8*N+1):
        c.append(x)
        x, y = cc*x-ss*y, ss*x+cc*y
    assert c[-1].lo <= 0 <= c[-1].hi
    c[-1] = interval(0)
    # h by trapezoidal lower and midpoint upper bounds
    z = [sqrt(1-1/(3*c[k]**2))-a for k in range(4*N+1)]
    h = [interval(0)]*(4*N+1)
    for i in reversed(range(2*N)):
        h[i] = h[i+1]+I((z[2*i]+z[2*i+2]).lo//2,z[2*i+1].hi)/(4*N)
    assert h[0].lo <= h0.lo <= h0.hi <= h[0].hi
    # f by midpoint upper bounds on its derivative
    f = [interval(0)]
    for i in range(2*N):
        v = c[2*i+1]
        f.append(f[-1]+v/sqrt(1+v**2)/(4*N))
    d = [h[i]-h[2*i]/2 for i in range(2*N+1)]
    b = [c[8*min(i,2*N-i)]**2 for i in range(2*N+1)]
    return c,f,d,b


def check_quarters(f,d,b):
    # Check at multiples of pi/2048, adding the interpolation correction.
    g = 2*N//1024
    assert g*1024 == 2*N
    h = [(-77+105*x)/160000+x*9/10000+x**2*205/100000 for x in b]
    a = [f[i]+lam*(h0-d[i])/2+h[i] for i in range(2*N+1)]
    ix = range(0,2*N+1,g)
    u = max((a[i]+f[2*N-i]-lam*d[2*N-i]/2).hi for i in ix)
    v = max((a[i]+f[2*N-i]-lam*d[2*N-i]/2+h[i]+lam*h0/2).hi for i in ix)
    w = max(a[i].hi+a[j].hi+f[2*N-i-j].hi for i in ix
            for j in range(0,2*N-i+1,g))
    for label, top, cap in [('one',u,15990), ('duplicate',v,18820), ('two',w,22610)]:
        value = I(top,top)-r/3+(step*g)**2
        print(label, upper(value), 'units of', Q, file=sys.stderr)
        assert value.hi*10**6 <= cap*S
    z = max((2*(a[i]+f[2*N-i]-lam*d[2*N-i]/2)-r*175*(1-b[i])/100000).hi
            for i in ix)
    orth = I(z,z)-2*r/3+(step*g)**2
    print('orthogonal', upper(orth), 'units of', Q, file=sys.stderr)
    assert orth.hi*10**6 <= 30220*S
    inc = 2*f[N//2]-exact_f(quarter/2)+lam*h0/2+h[0]
    assert inc.hi*10**6 < 8200*S
    assert (lam*h0/2+h[0]).hi*10**6 <= 6450*S


def main():
    c,f,d,b = samples()
    assert 113*pi.hi < 355*S
    check_quarters(f,d,b)
    print(N,Q,upper(h0))
    for i in range(2*N+1):
        si = c[8*N-4*i]
        co = c[4*i]
        tangent = c[8*N-2*i]/c[2*i]
        l = f[i]+f[2*N-i]-r/3
        assert min(si.lo,co.lo,tangent.lo,b[i].lo) >= 0
        print(lower(si),upper(si),lower(co),upper(co),lower(tangent),
              upper(tangent),lower(b[i]),upper(b[i]),upper(l),lower(d[i]))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
