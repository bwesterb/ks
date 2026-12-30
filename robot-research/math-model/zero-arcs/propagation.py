"""Check the forced selections and residual angular bounds in 027e."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

import check

assert __debug__
DELTA = [None, F(1,3), F(1,4), F(9,46), F(149,1000), F(37,400),
         F(1,20), F(1,33)]
UNIT = 10**6
SCALE = 10**9


def angular():
    check.check_pi()
    path = check.HERE / 'margin7.txt'
    L, B, C, P = check.check(path)
    N, profiles, Q = check.certificate(path)
    U = [sum(w[i] for e, p, w in profiles) for i in range(N+1)]
    lows = [min(U[i]+U[k-i]-Q[i,k-i] for i in range(k+1))
            for k in range(N, -1, -1)]
    assert B == lows[0]

    def score(d):
        x = N*d
        i = int(x)
        t = x-i
        return min([L, *lows[:i+1], (1-t)*lows[i]+t*lows[i+1]])

    for m in range(5, 8):
        d = DELTA[m]
        for k in range(m-4):
            r = m-k
            total = r*score((k+1)*d)
            if k == 1:
                total += score(d)-score(2*d)
            assert total > (r-1)*P + (r*(r-1)//2)*C
            print('remaining', m, k, r, 'surplus', total-(r-1)*P-(r*(r-1)//2)*C)


def selections(k):
    """Lists of k forced choices and a final blocked triple."""
    def extend(chain, f):
        j = len(chain)+1
        size = 3 if j == k+1 else 2
        for high in range(min(size, j-1)+1):
            for parents in combinations(range(1, j), high):
                row = parents+(0,)*(size-high)
                value = sum(f[i] for i in row)
                for a, b in combinations(parents, 2):
                    if a not in chain[b-1]:
                        continue
                    d = sum(f[i] for i in chain[b-1] if i != a)
                    root = isqrt(16*d*(3*f[a]+d))+1
                    h = (12*f[a]+5*d+root+8)//9
                    rest = sum(f[i] for i in row if i not in (a, b))
                    value = min(value, h+rest)
                if size == 2:
                    yield from extend(chain+(row,), f+(value,))
                elif value*DELTA[k+1] >= UNIT:
                    yield chain+(row,)

    yield from extend((), (UNIT,))


def positive_definite(matrix):
    """Eliminate without fractions, keeping positive pivots."""
    n = len(matrix)
    old = 1
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            for k in range(i+1, n):
                x = matrix[j][k]*pivot - matrix[j][i]*matrix[i][k]
                assert x % old == 0
                matrix[j][k] = x//old
        old = pivot


def verify(chain, nums):
    """Build twice the symmetric matrix of the vector certificate."""
    n = 2*len(chain)+1
    low, parent, orth = [], [], []
    for i, row in enumerate(chain):
        for j, p in enumerate(row):
            a = 2*i+j
            if p == 0:
                low.append(a)
            else:
                parent.append((a, [2*p-2, 2*p-1]))
            for k in range(j):
                orth.append((a, 2*i+k))
    matrix = [[0]*n for _ in range(n)]

    def add(i, j, weight):
        matrix[i][j] += weight
        matrix[j][i] += weight

    last = range(n-3, n)
    for i in last:
        add(i, i, -SCALE)
    total = 0
    for i in low:
        w = next(nums)
        assert w >= 0
        add(i, i, w)
        total += w
    assert total*DELTA[len(chain)] < SCALE

    def residual(i, group):
        w = next(nums)
        add(i, i, w)
        for j in group:
            add(i, j, -w)

    for i, group in parent:
        residual(i, group)
    for i, j in orth:
        add(i, j, next(nums))
    for i in range(n-3):
        residual(i, last)
    assert next(nums, None) is None
    positive_definite(matrix)


def chains():
    rows = iter((check.HERE / 'propagation.txt').read_text().splitlines())
    for k in range(2, 7):
        count = 0
        for chain in selections(k):
            key, *weights = next(rows).split()
            assert key == '-'.join(''.join(map(str, row)) for row in chain)
            verify(chain, map(int, weights))
            count += 1
        print('forced', k, 'certificates', count)
    assert next(rows, None) is None


def angles():
    # A lower bound in tenths of degrees for twice each cap radius.
    for d, angle in zip(DELTA[1:], [705, 600, 525, 454, 354, 258, 200]):
        if d == F(1,4):
            assert angle == 600
            continue
        x = F(angle*(check.PI+1), 3600*check.S)
        assert 0 < x < 1 and (x-x**3/6+x**5/120)**2 < d, (d, angle)


if __name__ == '__main__':
    angular()
    chains()
    angles()
