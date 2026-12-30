"""Directed score and finite bookkeeping check for 023b. Standard Python 3."""
from fractions import Fraction
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Run with assertions enabled")

bounds = runpy.run_path(str(Path(__file__).resolve().parents[1]/'four-bases/check.py'))
F, P, A, B, G = (bounds[k] for k in ('shared','private','A','B','G'))
from enclosures import S, pi, asin, sqrt, f

unit = 10**8
mate_only = 2349371
one_extra = 5157350

def single(k):
    return ((k+1)*G(Fraction(k,k+1))-k*G(1))/2

assert single(2).hi*unit < S*mate_only
assert (single(2)+single(3)).hi*unit < S*one_extra

def centre(m):
    if m == 0:
        return mate_only
    if m == 1:
        return one_extra
    return F(3,m+1)

def loss(k):
    angle = asin(1/sqrt(k))
    return 2*f(pi/4) - f(angle) - f(pi/2-angle)

assert loss(6).lo*unit > S*320000
assert loss(3).lo*unit > S*60000
same = 4*f(pi/4) - f(pi/2) - 3*f(pi/6)
assert same.lo*unit > S*1290000
assert A-B > 1290000

scores = {}
for m in range(7):
    for t in range(m,7-m):
        for u in range(7-m-t):
            q = (centre(m) + centre(t) + P(1,u)
                 + P(4,12-2*m) + P(4,12-2*t) + P(18,54-m-t+u))
            if q >= unit:
                scores[m,t,u] = q
print("Initial rows", scores)
assert scores == {
    (0,2,4): 100202842,
    (1,1,2): 100070460, (1,1,3): 100595260, (1,1,4): 101120060,
    (1,2,2): 101174021, (1,2,3): 101698821,
    (2,2,1): 100459942, (2,2,2): 102277582,
}

rows = {}
for (m,t,u),q in scores.items():
    # Missing contacts into each leaf set and missing loose joins.
    for a in range(max(0,u-2),13-2*m):
        for b in range(max(0,u-2),13-2*t):
            for e in range(16):
                slack = q-unit-2*B*(a+b+e)-(A-B)*(a*(m==2)+b*(t==2))
                if slack < 0:
                    continue
                nv, nw = t+u-a, m+u-b
                if u-a-b >= 2 and min(nv,nw) >= 3 and e <= 2*(min(nv,nw)-2):
                    continue  # Common saturation lemma.
                aa, bb = (max(a,b),min(a,b)) if m == t else (a,b)
                rows[m,t,u,aa,bb,e] = slack
print("Final rows", rows)
assert rows == {
    (1,2,2,1,0,0): 649221,
    (1,2,2,1,0,1): 124421,
    (1,2,2,2,0,0): 124421,
    (2,2,1,0,0,0): 459942,
    (2,2,2,1,0,0): 459942,
}
for (m,t,u,a,b,e),slack in rows.items():
    assert t == 2 and b == 0 and m+u >= 3
    assert slack < 1290000
    if slack > 124421:
        assert e == 0 and t+u-a >= 3 and u-a-b >= 1
        assert slack < 3*320000
    else:
        assert slack < 3*60000
print("All rows ruled out using the hand lemmas in 023b.")
