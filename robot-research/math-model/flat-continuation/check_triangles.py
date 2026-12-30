"""Small integer and interval checks for 031d. Run with assertions enabled."""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check_centres import quarter


def allowance(z, m, q):
    # The rightmost column of 031b.
    if z:
        return (155524, 382500 if q else 371660,
                546500 if q else 530500, 622096)[m]
    if m == 2:
        return (454320, 460200, 469875)[q]
    return (0, 234938, 0, 562925 if q else 540480, 622096)[m]


def centre_budget():
    A, B = 155524, 26240
    C = range(4)
    z = [1, 1, 0, 0]
    pairs = list(combinations(C, 2))[1:]  # omit 01, already in a base
    best, rows = 0, 0
    rows32 = []
    for bits in product(range(2), repeat=len(pairs)):
        cc = {p for p, use in zip(pairs, bits) if use}
        edges = cc | {(0, 1)}
        if any(set(combinations(t, 2)) <= edges for t in combinations(C, 3)):
            continue
        if len(edges) > 3:  # no triangle or square on these four centres
            continue
        q = [sum(i in p for p in cc) for i in C]
        for m in product(*(range(q[i], 5-z[i]-q[i]) for i in C)):
            if m[0] > m[1] or m[2] > m[3]:
                continue
            k = [z[i]+q[i]+m[i] for i in C]
            if any(k[i]+k[j] > 7 for i, j in cc):
                continue
            rows += 1
            v = 50*A + 14*B - 10**7
            v += sum(allowance(z[i], m[i], q[i])-B*m[i] for i in C)

            # Two independent lower bounds on the private deficit.
            d = 2 if m[0] == m[1] == 3 else 0
            unresolved = 0
            for i, j in pairs:
                if k[i] != 4 or k[j] != 4 or (i, j) in cc:
                    continue
                if i < 2 and (1-i, j) in cc:
                    continue
                unresolved += 1
            d = max(d, unresolved)
            if not cc and min(k) >= 3 and max(k) == 4:
                d = max(d, 1)
            best = max(best, v-(A-B)*d)
            if v >= (A-B)*d:
                rows32.append((m, tuple(k), tuple(sorted(cc)), v, d, v//(A-B)))
    print('centre rows', rows, 'upper at 32', best)
    assert best == 50436
    return rows32


# Angles are absent from these boxes. Use the absolute inner products
# for a hexagon and two squared inner products for a pentagon.
P = 1 << 18
U = P*P


def loss(l, h):
    # Lower bound for U * (1-2p)^2 when l/P <= p <= h/P.
    return max(0, P-2*h, 2*l-P)**2


def ratio(a, b, c, d):
    # p is in [0,1] and is a ratio with numerator in [a,b]
    # and positive denominator in [c,d].
    assert d > 0
    if a > d:
        return 100*U  # empty box
    return loss(P*a//d, -(-P*b//c) if c else P)


def hexagon(keep, target, negative):
    stack = [(0, 0, 0, P)]
    seen = 0
    while stack:
        a, b, c, h = stack.pop()
        seen += 1
        A, B, C = a+h, b+h, c+h
        if len(keep) == 6 and (A < b or B < c):
            continue  # all six terms are symmetric in a,b,c
        s = 0
        if 1 in keep:
            s += ratio(a*a, A*A, U, U)
        if 3 in keep:
            s += ratio(b*b, B*B, U, U)
        if 5 in keep:
            s += ratio(c*c, C*C, U, U)
        for i, x, y, z, X, Y, Z in [(0, a,c,b, A,C,B),
                                     (2, a,b,c, A,B,C),
                                     (4, b,c,a, B,C,A)]:
            if 1000*s >= target*U:
                break
            if negative:
                l, r = z*P+x*y, Z*P+X*Y
            else:
                l, r = z*P-X*Y, Z*P-x*y
            lo, hi = max(0, l, -r)**2, max(l*l, r*r)
            den = (U-x*x)*(U-y*y)
            if lo > den:
                s = 100*U  # impossible even if this term is omitted
                break
            if i in keep:
                s += ratio(lo, hi, (U-X*X)*(U-Y*Y), den)
        if 1000*s >= target*U:
            continue
        assert h >= 2
        h //= 2
        stack.extend((x, y, z, h) for x in (a, a+h)
                     for y in (b, b+h) for z in (c, c+h))
    print('hexagon', keep, target, 'negative', negative, 'boxes', seen)


def pentagon(keep, target):
    stack = [(0, 0, P)]
    seen = 0
    while stack:
        a, b, h = stack.pop()
        seen += 1
        A, B = a+h, b+h
        lo, hi = (a+b)*P-a*b, (A+B)*P-A*B
        bounds = [min(U, 2*(P-A)*(P-B)), ratio(a*(P-B), A*(P-b), lo, hi),
                  loss(a, A), loss(b, B), ratio(b*(P-A), B*(P-a), lo, hi)]
        if 1000*sum(bounds[i] for i in keep) >= target*U:
            continue
        assert h >= 2
        h //= 2
        stack.extend((x, y, h) for x in (a, a+h) for y in (b, b+h))
    print('pentagon', keep, target, 'boxes', seen)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    centre_budget()
    quarter(160, 1055, 2, 2, 2*155524+34160+51400-2*57500)
    for indices, t in [('01234', 700), ('0123', 480), ('0124', 690), ('1234', 180),
                       ('012', 480), ('014', 680), ('023', 399), ('123', 50), ('124', 150)]:
        pentagon(tuple(map(int, indices)), t)
    for indices, t in [('012345', 920), ('12345', 250), ('1234', 150), ('1235', 130)]:
        for neg in [False, True]:
            hexagon(tuple(map(int, indices)), t, neg)
