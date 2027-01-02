"""Weighted erasures, note 107zj. Integer arithmetic after the cited bounds."""
from functools import lru_cache
from math import isqrt
import sys

# 062d,e with 10^12 probability units and 16 angle units per degree.
SCALE = 10**12
A = 48044674420
B = 54845757597
DELTA = 2500000000
V = {480: 18281919199, 601: 21694434198, 602: 21719353956,
     603: 21744197128, 604: 21768963313, 631: 22407031011,
     632: 22429476005, 720: 24022337210}


def lines():
    assert 2*V[720] == A and 3*V[480] == B
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as f:
            values = dict(tuple(map(int, row.split())) for row in f)
        assert all(values[i] == v for i,v in V.items())
    # V bounds the concave majorant from above to within two units.
    p = 6*A-4*B+DELTA
    q = B-A
    def line(i):
        return 2880*q + i*p
    assert 2880*V[602] < line(602)
    assert 2880*(V[603]-V[602]-2) > p
    assert 2880*V[604] < line(604)
    assert 2880*(V[604]-V[603]+2) < p
    assert 2880*(V[602] + 2*(V[602]-V[601]+2)) < line(604)


def loss(w, m, u=0):
    return (6*w-2*m)*A+(2*m-4*w)*B+(w-u)*DELTA


def split(w, n, z, s):
    # w total, n total of neighbour entries, z on the shared rays,
    # s upper bound for the entries there. Private rays have minimum weight.
    assert 2880*z >= 632*s
    g = V[632]-V[631]+2
    assert V[632]-632*g > B-A
    return ((6*(w-z)-(n-s))*A+((n-s)-4*(w-z))*B
            + s*V[632]+(2880*z-632*s)*g)


# 104f,g through 23, 104d afterwards, 107zh at 28.
M = [0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36,39,42,45,48,51]
M.extend((11*n*n+529*n-250)//336 for n in range(24,38))
M[28] = 68


@lru_cache(None)
def layers(w, n):
    if not w:
        return 0
    return max(M[i] + layers(w-i, i) for i in range(1, min(n,w)+1))


def basic():
    for w in [39,48]:
        m = layers(w,30)
        print("Weights", w, m, loss(w,m))
        assert loss(w,m) < (4 if w == 39 else 5)*SCALE
    for tmax, nmax, threshold in [(13,33,4), (16,37,5)]:
        seq = []
        for t in range(1,tmax+1):
            w = 3*t
            for n in range(1,min(nmax,w)+1):
                m = M[n] + layers(w-n,n)
                seq.append((loss(w,m,max(0,2*n-w)),t,n,m))
        print("Bases", tmax, nmax, max(seq))
        assert max(seq)[0] < threshold*SCALE


def shared():
    seq = []
    for n in range(1,31):
        u = max(0,2*n-39)
        for s in range(1,min(39-n,n)+1):
            m = M[n] + M[s] + layers(40-n-s,s)
            if loss(40,m,u) >= 4*SCALE:
                assert (n,s,m) == (29,10,88)
                assert loss(40,m-1,u) < 4*SCALE
            else:
                seq.append((loss(40,m,u),n,m))
    assert 11*29**2 + 529*29 - 250 - 336*72 == 150
    assert 22*(61-60)+12*(95-(144-61)) > 150
    print("Shared", max(seq), split(40,176,21,92))
    assert split(40,176,21,92) < 4*SCALE


def three_holes():
    for t in (14,15):
        tab = {2: [], 3: []}
        for n in range(1,31):
            # j fourfold rays, h occurring at least three times, s shared.
            for j in range((3*t-n)//3+1):
                for h in range(j,(3*t-n-j)//2 + 1):
                    s = 3*t-n-j-h
                    if s > n:
                        continue
                    a,b,c,d = (2,1,2,1) if h <= 5 else (3,2,2,2)
                    w = a*n+b*s+c*h+d*j
                    mh = min(M[h],isqrt(h*h*(h-1))//2)
                    m = a*M[n]+b*M[s]+c*mh
                    v = loss(w,m,a*(n-s))
                    tab[a].append((v,n,j,h,s,w,m))
                    if v >= 4*a*SCALE:
                        assert (t,n,j,h,s,w,m) == (15,30,0,5,10,80,176)
                        assert loss(w,m-1,a*(n-s)) < 4*a*SCALE
        for a,seq in tab.items():
            print("Three holes", t, a, len(seq), max(seq))
    assert 11*30**2+529*30-250-336*75 == 320
    assert 22*(66-60)+12*(100-(150-66)) > 320
    print("Exceptional", split(80,352,40,182))
    assert split(80,352,40,182) < 8*SCALE


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions")
    lines()
    basic()
    shared()
    three_holes()
