"""Integer checker for the mirror overlap proof of the axial quartic."""
from pathlib import Path
import json

from check_circle import PI, UP, S, Rule, MARKS, arc, cell, check_pi, test


N = 35
PATTERNS = tuple(6-sum(s) for s in MARKS)


def costs(m, low, high, d, e):
    """Upper pressures times 84. d and e bound D_ij in order 01,02,12."""
    a,b,c = low
    x,y,z = high
    ab,ac,bc = d
    AB,AC,BC = e
    xab,xac,xbc = ab-x-y,ac-x-z,bc-y-z

    if m == 3:
        g0 = max(0,min(xab,xac))
        g1 = max(0,min(xab,xbc))
        g2 = max(0,min(xac,xbc))
        j0 = g0 + max(0,PI-AC-z) + max(0,ac-AB-y-z)
        j1 = g1 + max(0,PI-BC-z) + max(0,bc-AB-x-z)
        j2 = g2 + max(0,PI-BC-y) + max(0,bc-AC-x-y)
        loss = UP-a-b-c
    elif m == 2:
        g0 = 0
        g1 = g2 = max(0,xbc)
        j0 = max(0,min(ab-y,ac-z)) + max(0,PI-AC-z) + max(0,ac-AB-y-z)
        j1 = g1 + max(0,PI-BC-z)
        j2 = g2 + max(0,PI-BC-y)
        loss = UP-b-c
    elif m == 1:
        g0 = g1 = 0
        j0 = max(0,ac-z) + max(0,PI-AC-z)
        j1 = max(0,bc-z) + max(0,PI-BC-z)
        j2 = g2 = max(0,PI-z)
        loss = UP-c
    else:
        g0 = g1 = g2 = 0
        j0 = j1 = j2 = PI
        loss = UP

    # Twice the possible intersection of two sets of marks.
    o01 = max(0,g0+g1-xab) if m == 3 else 0
    o02 = max(0,g0+g2-xac) if m == 3 else 0
    o12 = max(0,g1+g2-xbc) if m >= 2 else 0
    if m == 2:
        o12 += max(0,g1+g2-2*PI+BC+y+z)
    h0,h1,h2 = j0-g0,j1-g1,j2-g2

    # One sixth for a pair, one fourteenth for a triple.
    p01 = 7*min(2*j0,2*j1,2*(h0+h1)+o01)
    p02 = 7*min(2*j0,2*j2,2*(h0+h2)+o02)
    p12 = 7*min(2*j1,2*j2,2*(h1+h2)+o12)
    p012 = min(6*j0,6*j1,6*j2,(6//max(1,3-m))*(h0+h1+h2))

    # Order of the eight rows is 000,001,...,111.
    L = 84*loss
    J0,J1,J2 = 42*j0,42*j1,42*j2
    return (L,L-J2,L-J1,L-J1-J2+p12,L-J0,L-J0-J2+p02,
            L-J0-J1+p01,L-J0-J1-J2+p01+p02+p12+p012)


def test_mirrors(box,rules,target):
    (a,b,c),(A,B,C) = box
    ab,ac,bc = d = arc(a*b//S),arc(a*c//S),arc(b*c//S)
    e = 2*UP-ac-bc,2*UP-ab-bc,2*UP-ab-ac
    totals = [0]*8
    for r in rules:
        if c > r.hi:
            continue
        f = r.f
        low = f(a),f(b),f(c)
        high = f(A)+1,f(B)+1,f(C)+1
        least = (a>=r.lo)+(b>=r.lo)+(c>=r.lo)
        most = (A>=r.lo)+(B>=r.lo)+(C>=r.lo)
        u = costs(least,low,high,d,e)
        for m in range(least+1,most+1):
            v = costs(m,low,high,d,e)
            u = tuple(map(max,u,v))
        if C > r.hi:
            u = tuple(max(x,0) for x in u)
        for i in range(8):
            totals[i] += r.w*u[i]
    return all(N*totals[i] < target*PATTERNS[i] for i in range(8))


def verify(row):
    lo,hi,table = row
    assert type(lo) is int and type(hi) is int and lo < hi
    rules = [Rule(*r) for r in table]
    assert rules
    weight = sum(r.w for r in rules)
    if lo < 4400:
        # Original symmetric marks suffice here. The original test
        # multiplies its pressure by 31, so reduce the target by 31/N.
        target = 6*PI*weight*31//N
        def ok(box):
            return test(box,rules,target,False)
    else:
        target = 42*PI*weight
        def ok(box):
            return test_mirrors(box,rules,target)

    stack = [(S//6,S//2,lo*(S//10000),hi*(S//10000))]
    visits = 0
    while stack:
        b,B,h,H = stack.pop()
        visits += 1
        box = cell(b,B,h,H,False)
        if box is None or ok(box):
            continue
        assert max(B-b,H-h)>1,(visits,b,B,h,H)
        if B-b >= H-h:
            t = (b+B)//2
            stack.extend(((b,t,h,H),(t,B,h,H)))
        else:
            t = (h+H)//2
            stack.extend(((b,B,h,t),(b,B,t,H)))
    return visits


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_pi()
    data = json.loads(Path(__file__).with_name("mirror_rules.json").read_text())
    assert data and 3*data[0][0] <= 10000 and data[-1][1] >= 5000
    assert all(x[1] == y[0] for x,y in zip(data,data[1:]))
    visits = 0
    for row in data:
        count = verify(row)
        print(*row[:2], "rules", len(row[2]), "boxes", count)
        visits += count
    print("verified",len(data),"intervals and",visits,"boxes")


if __name__ == "__main__":
    main()
