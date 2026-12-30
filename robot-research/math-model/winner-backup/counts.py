"""Integer bookkeeping and optional comparison with 029b on base graphs."""
from collections import Counter
from pathlib import Path
import runpy
from backup import A, R, UNIT, S, f, pi

B = 26240
C = 39710
RAW = {
    '00': (0, 234938, 469875, 562925),
    '10': (A, 382500, 545985),
    '11': (2*A, 535000),
    '20': (2*A, 3*A),
    '21': (3*A,),
    '22': (),
}
RANGES = (0, 7961, 68428, R)


def private(m):
    return min(2, m)*A + max(0, m-2)*B


def raw(t, m):
    z = sum(map(int, t))
    assert len(RAW[t]) == 4-z
    return RAW[t][m] if m+z < 4 else (m+z)*A


def check():
    # 013 and 011, with G(u) = 2 f(pi*u/2).
    assert (2*f(pi/4)-f(pi/2)).hi*UNIT <= A*S
    assert (3*f(pi/6)-2*f(pi/4)).hi*UNIT <= B*S
    assert (3*f(pi/3)-2*f(pi/2)).hi*UNIT <= raw('00', 1)*S
    for m in range(2, 5):
        val = (4+m)*f(2*pi/(4+m))-4*f(pi/2)
        assert val.hi*UNIT <= raw('00', m)*S
    assert (4*f(pi/4)+3*f(pi/3)-4*f(pi/2)).hi*UNIT <= raw('10', 2)*S
    assert 2*A+25000+400 <= 4*(A-R)
    assert 2*A-2*R >= 160000
    assert A-B >= R+400

    # Shared transfers, including the first m with m+z >= 4.
    for t, other in [('10', 0), ('11', 1), ('21', 2)]:
        for m in range(4-other):
            if (t, m) == ('10', 0):
                continue
            for d in (0, R):
                assert raw(t, m)-private(m+1)-(m+other)*(d+400) >= R-d

    for r in RANGES:
        h = A+r
        expected = [469875-2*h, max(382500-h, 545985-2*h),
                    max(311048, 535000-h), 2*A, 3*A, 4*A]
        assert [price(t, r) for t in RAW] == expected
        print("r", r, "coefficient", 2*h, "prices", expected)

    diff = []
    for t in RAW:
        a, b = map(int, t)
        price0 = price(t, 0)
        if t == '10':
            assert A+R//2 <= price0
        diff.append((a+b)*A+2*(2-a)*C-price0)
    assert diff == [13, 7, 10992, 0, 0, 0]


def price(t, r):
    # For larger m, raw(t,m)-(A+r)m is nonincreasing.
    return max(raw(t, m)-(A+r)*m for m in range(int(t == '10'), len(RAW[t])+1))


def bounds(g):
    p = sum(3-v.bit_count() for h in g for v in h)
    c = Counter()
    for h in g:
        for i, v in enumerate(h):
            for j in range(i):
                if v >> j & 1:
                    a, b = sorted([v.bit_count()-1, h[j].bit_count()-1], reverse=True)
                    c[str(a)+str(b)] += 1
    old = sum(k*((int(t[0])+int(t[1]))*A+2*(2-int(t[0]))*C) for t, k in c.items())
    new = max(-((sum(price(t, r)*k for t, k in c.items())-2*r*p-UNIT)//(2*(A+r)))
              for r in RANGES)
    return -((old-UNIT)//(2*A)), new


def census():
    flat = Path(__file__).resolve().parents[1] / 'flat-data' / 'check.py'
    graphs = runpy.run_path(str(flat))['graphs']
    for n in (29, 30):
        for T in (11, 12, 13, 14):
            rows = [bounds(g) for g in graphs(T, 3*T-n)]
            gains = Counter(b-a for a, b in rows)
            assert min(gains) >= 0
            print(n, T, len(rows), *(min(x) for x in zip(*rows)), dict(sorted(gains.items())))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
    census()
