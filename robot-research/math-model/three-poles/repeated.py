"""Examples with two or three coincident failures. Integer arithmetic."""
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"base-types"))
from profiles import bits, rows

POLES = ((505,190,-130), (-178,521,70), (146,-22,535))


def dot(v,w,m=1):
    return v[0]*w[0]+m*v[1]*w[1]+v[2]*w[2]


def positive(a,b):
    # Sign of a + sqrt(5) b, excluding boundary.
    assert a*a != 5*b*b
    return a > 0 if a*a > 5*b*b else b > 0


def hit(v,p):
    x,y,z = v
    i,j,k = p
    a,b = x*i+z*k,y*j
    return positive(2*(a*a+5*b*b)-dot(v,v,5)*dot(p,p),4*a*b)


def check(n):
    v = [tuple(map(int,l.split())) for l in (HERE/f"miss{n}.txt").read_text().splitlines()]
    assert len(v) == n
    assert all(dot(x,x,5)*dot(y,y,5) > dot(x,y,5)**2 for x,y in combinations(v,2))
    assert all(dot(p,p) == 555**2 for p in POLES)
    assert all(dot(p,q) == 0 for p,q in combinations(POLES,2))
    g = {1<<i:sum(1<<j for j,y in enumerate(v) if not dot(x,y,5)) for i,x in enumerate(v)}
    B = [x|y|z for x,y,z in combinations(g,3) if g[x]&y and g[x]&z and g[y]&z]
    assert not any(rows(g,B))
    assert all(any(rows(g,[b for b in B if not b&x])) for x in g)
    S = [sum(1<<i for i,y in enumerate(v) if hit(y,p)) for p in POLES]
    F = []
    for s in S:
        b, = (b for b in B if not b&s)
        F.append(tuple(x.bit_length()-1 for x in bits(b)))
    gaps = [i for i in range(n) if not (1<<i)&sum(S)]
    print(n,len(B),sum(v.bit_count() for v in g.values())//2,F,gaps)
    necessary = [f for f in B if any(rows(g,[b for b in B if b != f]))]
    assert not any(rows(g,necessary))
    assert len(necessary) == {33:17,44:20}[n]
    print("omitted", [tuple(x.bit_length()-1 for x in bits(b)) for b in B if b not in necessary])
    assert len(set(F)) == {33:2,44:1}[n]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    check(33)
    check(44)
