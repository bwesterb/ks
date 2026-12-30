"""One-variable tests and the area constant in 045b. Run from this folder."""
from check import N, S, I, f, h0, interval, make_h, pi, q, slope, sqrt, step


def main():
    H = make_h()
    u = []
    v = []
    for i in range(2*N+1):
        s = step*i
        w = 17*(2*f(s/2)-s*slope)
        d = 2*H[i]-H[2*i]
        u.append((w-4*d).hi)
        if i <= N:
            v.append((w-8*H[i]).hi)
    # Pairs of nodes with indices summing to at most 2N.
    best = u[0]
    pair = 2*u[0]
    for x, y in zip(u, reversed(u)):
        best = max(best, x)
        pair = max(pair, best+y)
    single = max(v)
    gap = 17*(1/sqrt(2)-interval(2)/3)
    a = (gap/2+I(single, single)+step**2/4+4*h0)/25
    b = (gap+I(pair, pair)+step**2/2+8*h0)/25
    upper('one quarter, one mark', a, 14545)
    upper('two quarters, two marks', b, 29090)
    upper('increment', 4*h0/25, 14291)

    area = (3*sqrt(2)-4)/16
    upper('odd cycle', area, 15166)
    upper('cost per odd cycle', area*8/25, 4854)
    assert 68*14545+2*4854 < 10**6
    assert 66*14545+8*4854 < 10**6

    A = 2*f(q/2)-interval(1)/3
    F = 9*f(pi/3)-2
    upper('64 distinct marks', 64*A, 995400)
    upper('a branching shared ray', 59*A+F, 988100)


def upper(name, value, target):
    assert value.hi*10**6 <= target*S
    print(name, 'upper in units of 1e-8', -(-value.hi*10**8//S),
          'allowed', target*100)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
