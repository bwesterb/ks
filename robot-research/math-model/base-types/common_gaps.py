"""Loss of several pair gaps on the same side of one label."""
from itertools import product
from side_repairs import MonotoneTable, certificate, check, check_pi


def gap_costs(table, limit):
    n, rows, _ = certificate(table)
    for e, p, w in rows:
        assert 2*e < n and w == sorted(w)

    def loss(i):
        # The two extreme limits from inside this cell, before clipping.
        return max(sum(max(0, p-w[k]-w[n-k])
                       for e, p, w in rows if e <= min(i, n-i-1))
                   for k in (i, i+1))

    def overlap(i, j):
        assert i <= j
        return sum(max(0, p-w[j+1]-w[n-i])
                   for e, p, w in rows if e <= min(i, n-j-1))

    one = [loss(i) for i in range(n)]
    dp = one
    result = [0, max(dp)]
    for _ in range(2, limit+1):
        dp = [one[j]+max(dp[i]-overlap(i, j) for i in range(j+1))
              for j in range(n)]
        result.append(max(dp))
    return result


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    table = MonotoneTable()
    L, B, C, P = check(table)
    gap = gap_costs(table, 3)
    print('one side', *gap)
    assert gap == [0, 11453537554, 22195695213, 30156400621]
    assert gap[1] <= P-B

    def threshold(labels, free):
        b = sum(labels)
        twice = 2*(P-(9-b)*(P-L))
        for i, t in enumerate(free):
            r = labels[i//2]
            assert t <= r
            twice -= gap[r-t]
        return -(-twice//(2*C))

    for labels in [(3,), (3,1), (2,2), (3,1,1), (2,2,1),
                   (3,1,1,1), (2,2,2), (2,2,1,1)]:
        bounds = [36]*3
        k = 2*len(labels)
        for t in product(range(3), repeat=k):
            f = sum(t)
            if f > 2 or any(x > labels[i//2] for i, x in enumerate(t)):
                continue
            m = threshold(labels, t)
            bounds[f] = min(bounds[f], m)
            if labels in [(3,1), (2,2)]:
                print(labels, t, m)
        print('minimum', labels, *bounds)


if __name__ == '__main__':
    main()
