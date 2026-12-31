"""Directed two-angle bounds in 057w. No third-party dependencies."""
from turn_samples import I, N, S, h0, interval, quarter, samples, step

r = interval(1)
pitch = 2*N//256
assert 256*pitch == 2*N
_, fs, ds, xs = samples()
ix = range(0,2*N+1,pitch)
f = [fs[i] for i in ix]
d = [ds[i] for i in ix]
x = [xs[i] for i in ix]
e = pitch*step
K = [200*(-77+105*z)/32 + 900*z + 2050*z**2 for z in x]
K = [K[i]+37000*(h0-d[i]-d[256-i]) for i in range(257)]

def h(i):
    if i == 0:
        return h0
    if i > 256:
        return interval(0)
    return d[i]+h(2*i)/2

def main():
    peak = [-S,-S]
    transfer = [3000*(i*e-quarter/2) for i in range(257)]
    gain = [37000*(d[i]+d[256-i]-h(i)) for i in range(257)]
    s = [875*(1-v) for v in x]
    c = 2*r/3
    for i in range(257):
        for j in range(i,257):
            w = K[i]+K[j]+10**6*(f[256-i]+f[j]+f[256-j+i]-c)-s[j-i]
            peak[0] = max(peak[0],w.hi)
            peak[1] = max(peak[1],(w+gain[i]+transfer[j-i]).hi)
    for value in peak:
        v = I(value,value)+10**6*e**2
        print('upper',-(-v.hi//S))
        assert v.hi <= 25500*S
    slack = 36*15600-548970
    assert slack < 2*4920+2*2400
    assert slack < 2*(29760-25500)+2*2400

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
