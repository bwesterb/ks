"""Verify the finite counts in 034e. Run check_six.py for its inputs."""
from check_six import A, C, EDGES, UNITS


def partitions(n, count, least=3):
    if not count:
        if not n:
            yield ()
        return
    for d in range(least, n//count + 1):
        for rest in partitions(n-d, count-1, d):
            yield (d,)+rest


def losses(n):
    for k in range(6, (n-3)//3+1):
        for row in partitions(n-3, k):
            saving = sum(d <= 4 for d in row)
            delta = sum(EDGES[d]-d for d in row)
            if row[-1] == 12:
                assert row == (3,3,3,3,3,12)
                saving += 2
            if row[-2:] == (5,10):
                assert row == (3,3,3,3,5,10)
                saving += 1
            yield 4 + saving - delta


def angular(n, loss, t, r):
    w = 3*t-n
    assert 0 <= w <= 10
    m = 2*n-loss+r
    extra = m-3*t
    f = EDGES[w]
    q = 2*(extra+f)
    diff = q - 6*t + 3*r
    # All bounds here are in units of 10^(-10).
    linear = 1000*(q*A + 2*C*(2*w-f))
    tangent = (1000*(6*t-3*r) + 310*max(0,diff))*A
    if (n,t,r) in ((29,12,2), (30,12,2)):
        assert min(linear, tangent) >= 1000*UNITS
        flat = (1000*(6*t-3*r)+705*diff+218*(2*w-f))*A
        assert flat == 64270*A
        higher = 0
        for s in range(1,w):
            miss = max(0,6-(s-1))
            charge = (2*(extra+EDGES[s])*1000 + 1800*(w-s))*A
            charge += 1000*(2*(s+w-EDGES[s])-miss)*C
            higher = max(higher, charge)
        assert higher < flat
        return flat
    return min(linear, tangent)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    expected = [10,10,8,8,6,6,4,3,2,2]
    for n in range(21,31):
        loss = min(losses(n))
        assert loss == expected[n-21]
        worst = max((angular(n, loss, t, r), t, r)
                    for t in range((n+2)//3, min(12,n-14)+1)
                    for r in range((n-3)//3))
        assert worst[0] < 1000*UNITS
        print('n', n, 'loss', loss, 'worst charge in 1e-10, T, r', worst)
