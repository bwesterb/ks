"""Test the class sizes and numbers of external contacts of 072c."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys


def class_prices(stream):
    """The internal graph, all the allowable choices of external degrees."""
    res = Counter()
    seen = Counter()
    for line in stream:
        g = list(map(int,line.split()))
        n = len(g)
        assert n <= 11
        seen[n] += 1
        mates = [[j for j in range(n) if (s>>j)&1 and s&g[j]] for s in g]
        r = [len(t)//2 for t in mates]
        m = [s.bit_count()-len(t) for s,t in zip(g,mates)]
        z = [sum(r[j]>1 for j in t) if r[i]>1 else 0
             for i,t in enumerate(mates)]
        low = {i for i in range(n) if g[i].bit_count()==2}
        base = sum(r[i]*(m[i]+z[i]+(i in low)) for i in range(n))
        gains = sorted((r[i] for i in range(n) if i not in low), reverse=True)
        for d in range(len(low),n+1):
            res[n,d] = max(res[n,d], base+sum(gains[:d-len(low)]))
    assert seen == {3:1,5:1,6:2,7:2,8:4,9:11,10:26,11:69}
    return res


def partitions(n, k, least=3):
    if k == 1:
        if n >= least and n != 4:
            yield (n,)
        return
    for i in range(least, n//k+1):
        if i != 4:
            for tail in partitions(n-i, k-1, i):
                yield (i,)+tail


def check(table, prices, a, counts, large):
    n,k = sum(a),len(a)

    def cost(size):
        small = min(size, n-size)
        return table[small][(n-small <= 23)+(n-small <= 19)]

    counts['sizes'] += 1
    ranges = [range(cost(s), min(s,n-s,2*(k-1))+1) for s in a]
    if not all(ranges):
        return
    counts['ranges'] += 1
    for d in product(*ranges):
        if sum(d)%2:
            continue
        counts['even'] += 1
        limit = [[0]*k for _ in range(k)]
        for i,j in combinations(range(k),2):
            cap = 1 if a[i] == a[j] == 3 else 2
            need = cost(a[i]+a[j])
            limit[i][j] = limit[j][i] = min(cap, (d[i]+d[j]-need)//2)
        if any(min(r) < 0 or sum(r) < v for r,v in zip(limit, d)):
            continue
        counts['pairs'] += 1
        if a[-1]>=12:
            large[a] += 1
            continue
        if all((s,v) in prices for s,v in zip(a,d)):
            total = sum(prices[s,v] for s,v in zip(a,d))
            counts['max price'] = max(counts['max price'],total)
            assert total <= 64, (a,d,total)


def main():
    table = {}
    for line in Path(sys.argv[1]).read_text().splitlines():
        m,b,c,*data = map(int,line.split())
        table[m] = data
    assert sorted(table)==list(range(3,16))
    prices = class_prices(sys.stdin)
    counts,large = Counter(),Counter()
    for n in range(9,32):
        for k in range(3,n//3+1):
            for a in partitions(n,k):
                check(table,prices,a,counts,large)
    print(dict(counts))
    for a in sorted(large):
        print(a,large[a])


if __name__ == '__main__':
    main()
