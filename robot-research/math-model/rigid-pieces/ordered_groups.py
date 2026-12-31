"""Use the small-side table of boundary_sizes.cpp to test ordered groups."""
from itertools import combinations, product
from collections import Counter
import sys


def compositions(total, k):
    """First and last at least six. Others at least three. No four."""
    if k == 1:
        if total >= 6:
            yield (total,)
        return
    for s in range(3, total-3*k+1):
        if s != 4:
            for tail in compositions(total-s, k-1):
                yield (s,)+tail


def test(table, a, counts):
    n, k = sum(a), len(a)

    def cost(size, prefix=False):
        small = min(size, n-size)
        need = 1 + (n-small <= 23) + (n-small <= 19)
        return table[small][3*int(prefix)+need-1]

    counts['orders'] += 1
    for j in range(1, k):
        s = sum(a[:j])
        if cost(s, True) > min(s, n-s, 2*j*(k-j)):
            return
    counts['prefix'] += 1
    ranges = []
    for i, size in enumerate(a):
        end = i in (0, k-1)
        low = cost(size, end)
        high = min(size-2*end, n-size, 2*(k-1))
        ranges.append(range(low, high+1))
    if not all(ranges):
        return
    counts['degrees'] += 1
    assert k >= 3
    for d in product(*ranges):
        if sum(d)%2:
            continue
        counts['even'] += 1
        limit = [[0]*k for _ in range(k)]
        for i,j in combinations(range(k), 2):
            end = (i,j) in ((0,1), (k-2,k-1))
            need = cost(a[i]+a[j], end)
            limit[i][j] = limit[j][i] = min(2, (d[i]+d[j]-need)//2)
        if any(min(r) < 0 or sum(r) < v for r,v in zip(limit, d)):
            continue
        counts['pairs'] += 1
        if any(x == v and (not any(r[:i]) or not any(r[i+1:]))
               for i,(r,x,v) in enumerate(zip(limit, a, d))):
            continue
        raise AssertionError((a,d,limit))


def main():
    table = {}
    graphs = marks = 0
    for line in sys.stdin:
        m,b,c,*data = map(int,line.split())
        assert len(data) == 6 and m not in table
        graphs += b
        marks += c
        table[m] = data
    assert sorted(table) == list(range(3,16))
    print('graphs, marked sides', graphs, marks)
    counts = Counter()
    for n in range(12, 32):
        for k in range(2, 9):
            for a in compositions(n, k):
                if a[0] >= 6:
                    test(table, a, counts)
    print(dict(counts))


if __name__ == '__main__':
    main()
