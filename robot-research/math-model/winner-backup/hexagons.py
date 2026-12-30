"""Small arithmetic and certificate checks for 046c."""
from math import isqrt
from itertools import combinations
from collections import Counter
import backup as bk
from mixture import bad, A, R, UNIT

K = 60000


def angles():
    q = bk.pi/4
    d = 1+bk.cos(q/2)**2
    g = bk.sin(q/2)/(2*bk.pi*d*bk.sqrt(d))
    assert UNIT*g.lo >= 4*K*bk.S
    assert bk.single(bk.ANGLE//4) == A
    intervals = [(0, bk.ANGLE//4)]
    count, margin = 0, UNIT
    while intervals:
        i, j = intervals.pop()
        loss = A-bk.single(j)
        if loss >= R:
            continue
        rem = 103600+loss-bad(i)
        if rem >= 0:
            count += 1
            margin = min(margin, rem)
        else:
            assert j-i >= 2, (i, j, rem)
            mid = (i+j)//2
            intervals.extend([(i, mid), (mid, j)])
    print('good intervals', count, 'margin', margin)
    assert 2*(A-K) >= R+103600
    assert A+79420-K >= R+103600
    assert A-K >= R+400


def arithmetic(n):
    w = 42-n
    E = 2*n-45
    p = n-w

    def excess(s, ell, o=8):
        return 416070*E+299300*(2*w-s)+65092*ell+27361*o-116381*p-UNIT

    assert excess(7, 7) < 0
    cases = []
    for s in range(7):
        for a in range(s+1):
            b = s-a
            c, rem = divmod(2*w-a-2*b, 3)
            if rem or min(c, w-a) < 0:
                continue
            t = b+c
            if 4*(w-a)**2 > t*t*(t-1) or (t, w-a) in [(8, 10), (9, 12)]:
                continue
            top = isqrt(c*c*(c-1))//2
            if 1 <= c <= 4:
                top = min(top, c-1)
            u = w-3*c+top
            ell = u+min(u, a//2)
            if excess(s, ell) >= 0:
                cases.append((a, b, c, u, ell))
    if n == 29:
        assert cases == [(0, 4, 6, 1, 1), (2, 3, 6, 1, 2), (5, 0, 7, 0, 0)]
    else:
        assert cases == [(1, 4, 5, 2, 2), (4, 1, 6, 0, 0)]
    print(n, 'rows', cases)
    assert excess(5, 0, 4) < 0

    def xy(s, ell, M):
        W = 2*w-s
        Q = 311048*W+79420*ell
        x = 453048*E-142000*p-71000*M+Q-UNIT
        y = 9686500*E-2414000*p+1373314*M+17*Q+16*122963*W+25*48530*4-25*UNIT
        return x, y

    assert xy(5, 1, 4)[0] == -54948
    assert xy(5, 1, 3)[1] == (-16714 if n == 29 else 17838)
    assert 17838 < 17*10992
    if n == 30:
        assert xy(5, 2, 2)[1] == -5336
        assert xy(5, 2, 3)[0] == 95472 < 2*min(79420, 55200)
    else:
        assert xy(4, 0, 3)[0] == 247680 < 5*55200

# Direct edges, pairs joined through vertices 6..9, matching,
# and weighted walks closed by the last edge.
ROWS = [
    ('01 12 23 34 45', '03 25 04 15', '01 36 27 48 59',
     [(2,'012348'), (1,'019548'), (2,'123459')]),
    ('01 12 23 34 45', '03 25 05 14', '01 36 27 58 49',
     [(1,'012758'), (1,'019436'), (2,'063458'), (2,'127549')]),
    ('01 02 23 04 45', '25 34 13 15', '01 26 47 38 59',
     [(2,'018374'), (2,'019562'), (1,'237456')]),
    ('01 02 03 14 15', '24 25 34 35', '01 26 57 48 39',
     [(1,'026483'), (1,'027593'), (2,'146275'), (2,'148395')])
]


def certificates():
    for direct, paths, matching, walks in ROWS:
        edges = set(map(frozenset, direct.split()))
        for i, pair in enumerate(paths.split(), 6):
            edges.update(frozenset((str(i), j)) for j in pair)
        degree = Counter(i for e in edges for i in e)
        assert [degree[str(i)] for i in range(10)] == [3]*6+[2]*4
        selected = list(map(frozenset, matching.split()))
        assert set(selected) <= edges
        assert sorted(''.join(matching.split())) == list('0123456789')
        for x, y in combinations(selected, 2):
            # One or two intervening edges in the line graph.
            assert any(a & x and b & y and a & b for a in edges for b in edges)
        load = Counter()
        for k, walk in walks:
            assert len(set(walk)) == len(walk) == 6 and k > 0
            for i, j in zip(walk, walk[1:]+walk[:1]):
                load[frozenset((i,j))] += k
        assert set(load) <= edges
        for edge in edges:
            assert load[edge] <= sum(degree[i]-1 for i in edge)
        total = sum(k for k, _ in walks)
        assert total >= 5
        print(matching, 'weight', total)
    assert 2*UNIT+3*6*2*A < 3*UNIT
    assert 920*K == 1000*55200


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    angles()
    arithmetic(29)
    arithmetic(30)
    certificates()
