"""Integer verification for 036. Run with Python 3 and assertions enabled."""
from bisect import bisect_left
from math import comb
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from enclosures import S, cos, f, interval, pi, sin

W = 10**11
M = 240
R = 6
DEGREES = (4, 10, 14, 26)
DEN = 2**max(DEGREES)


def up(n, d):
    return -(-n//d)


def read():
    lam, g, phi = [list(map(int, row.split())) for row in
                   (HERE/'weights.txt').read_text().splitlines()]
    assert len(lam) == len(DEGREES) and min(lam) >= 0
    assert len(g) == M//2+1 and max(g) <= 0
    assert len(phi) == M//2 and min(phi) >= 0 and not any(phi[:81])
    phi += [0]*(M+1-len(phi))
    assert 314*S < 100*pi.lo and 7*pi.hi < 22*S
    # |phi'| <= 43/10000 in radians, using pi > 3.14.
    assert max(abs(y-x) for x, y in zip(phi, phi[1:]))*2*M*10000*100 <= 43*314*W
    assert 12*sum(l*l*q for l, q in zip(DEGREES, lam)) < W
    return lam, g+g[-2::-1], phi


def quarter(g, phi):
    # Upper bounds on f at the M+1 knots, in units of 1/W.
    F = [up(f(pi*i/(2*M)).hi*W, S) for i in range(M+1)]
    q = [0]
    for j in range(1, M+1):
        stops = [q[i]+g[i]+F[j-i]-(phi[j-i] if j<M else 0)
                 for i in range(1, j)]
        q.append(max([F[j], *stops]))
    # Subtract f(pi/2) = 1/3.
    return q[M] - W//3


def coefficients(lam):
    # sum_l lam_l P_l(t) = sum_k a[k] t^(2k) / DEN.
    a = [0]*(max(DEGREES)//2+1)
    for l, w in zip(DEGREES, lam):
        for j in range(l//2+1):
            a[l//2-j] += (DEN >> l)*w*(-1)**j*comb(l, j)*comb(2*l-2*j, l)
    assert sum(a) == DEN*sum(lam)
    return a


def contact(lam, g, phi):
    a = coefficients(lam)
    d = up(3*sum(a)+6*a[0], DEN)
    # The nine matrix entries give 9 for k=0. For k>0 their
    # 2k-th powers sum to (1 + u_k(x))(1 + u_k(y)) - 1,
    # where u_k(t) = cos(t)^(2k) + sin(t)^(2k).
    base = (9*a[0]-sum(a[1:]))*S*S
    table = []
    for i in range(R*M//2+1):
        x = pi*i/(2*R*M)
        c, s = cos(x), sin(x)
        assert c.hi-c.lo < S//10**20
        terms = [1+c**(2*k)+s**(2*k) for k in range(1, len(a))]
        assert all(t.lo >= 0 for t in terms)
        vals = [t.hi if z>=0 else t.lo for z,t in zip(a[1:], terms)]
        weighted = [z*v for z,v in zip(a[1:], vals)]
        k, r = divmod(i,R)
        cost = up(-g[k]*(R-r)-g[k+1]*r, R)
        table.append((c.lo, vals, weighted, cost))

    # Interpolate phi against 1-cos(angle) at the coarse knots.
    # A separate error allowance in the note converts to angular interpolation.
    knots = [S-table[i*R][0] for i in range(M//2+1)]
    assert all(x < y for x,y in zip(knots, knots[1:]))
    assert all(abs(q-p)*100*S <= (y-x)*W for x,y,p,q in
               zip(knots,knots[1:],phi,phi[1:]))

    def penalty(c, e):
        t = S-(c*e//S)
        j = bisect_left(knots,t)
        if j == 0 or j == len(knots):
            return 0
        x,y = knots[j-1:j+1]
        return up(phi[j-1]*(y-t)+phi[j]*(t-x), y-x)

    price = 0
    for i, (c, arow, _, cost) in enumerate(table):
        for e, _, brow, fee in table[:i+1]:
            total = base + sum(x*y for x,y in zip(arow,brow))
            p = up(2*total,DEN*S*S) + cost + fee + penalty(c,e)
            price = max(price,p)
    return d, price


def check():
    lam, g, phi = read()
    a = quarter(g,phi)
    d, p = contact(lam,g,phi)
    print('units 1/',W)
    print('quarter',a,'diagonal',d,'mesh contact',p,'maximum penalty',max(phi))
    # Verify the rounded error terms from the proof.
    delta = interval(11)/(7*M)     # longer than one coarse spacing
    h = delta/R
    gap = 36000                    # 0.00000036
    extra = 380000                 # 0.00000380
    assert (delta**2/120).hi*W < gap*S
    # 1/sqrt(2) < 71/100. Last term generously rounds the cosine errors.
    bound = h**2/4 + 43*71*h/10**6 + delta**2/800 + interval(1)/10**15
    assert bound.hi*W < extra*S
    p += extra
    missing = 2*d + 7*max(phi)
    total = 60*a + 150*gap + 10*d + 45*max(p,missing)
    print('contact',p,'no contact',missing,'total',total)
    assert total < W


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
