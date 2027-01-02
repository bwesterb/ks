"""Exact overlap and inclusion bounds in 107zm."""
from fractions import Fraction as Q
from pathlib import Path
from sector_mix import DEN, S, knots, lower_exp

N = 60
H = Q(19,5*N)
KAPPA = Q(871729,10**6)
ETA = Q(527,10**6)


def verify(path):
    with open(path) as f:
        n,den,p = map(int,next(f).split())
        rows = [list(map(int,l.split())) for l in f]
    assert n == N == len(rows) and den == DEN and p >= 0
    total = p + sum(row[0] for row in rows)
    lower = [Q(p,4)]*(2*N+2)
    q = knots(N,H)
    pairs = 0
    over = {}
    for i,row in enumerate(rows,1):
        mass,*a = row
        assert mass >= 0 and len(a) == 2*i+1
        assert all(0 <= v <= mass for v in a)
        for t in range(-i,i+1):
            for u in range(t,1-t):
                pairs += 1
                b = a[t+i]+a[u+i]
                loss = max(0, b*S-mass*q[-t-u], 2*(b-mass)*S)
                over[t,u] = over.get((t,u),0) + loss
        for t in range(-i+1,N+2):
            lower[t+N] += a[t+i] if t <= i else mass
    margins = []
    for t,b in zip(range(-N,N+2), lower):
        z = Q(1) if t > N else 1/(1+lower_exp(-2*t*H))
        if 0 <= t <= N:
            z += H*H/16
        margins.append(b/(total*z))
    k = min(margins)
    eta = Q(max(over.values()),2*S*total)
    print("Mass, pairs, floor k in billionths, ceiling eta",
          total, pairs, int(10**9*k), -((-eta*10**9)//1))
    assert k >= KAPPA and eta <= ETA
    assert 15*KAPPA - 144*ETA > 13


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions")
    verify(Path(__file__).with_name("overlap_lengths.txt"))
