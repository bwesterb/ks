"""062h. Prove the gain on every three-gap half in millionths."""
from functools import lru_cache
from itertools import product

UNIT = 10**6  # one millionth, in the trillionths of loss_arcs


def angles(q, f, reserve=lambda j: 0):
    # Slack from the tangent at h degrees. An input bin is
    # [j/16,(j+1)/16] degrees. Use concavity as in two_holes.py.
    def slack(h, j):
        i = 16*h
        z = j if j >= i else j+1
        e = 1 if z >= i else -1
        return max(0, q[i]-2-q[z]+abs(z-i)*(q[i+e]-q[i]-2))

    # Each long gap can contribute one quarter of its slack to a comparison.
    # F is in billionths on eighth-degree bins. Above a=60 use monotonicity
    # in a, and above b=60 take zero.
    N = 1440
    v = [280*UNIT]*N
    for i in range(160, N):
        t = slack(45, i)//4
        if t >= 280*UNIT:
            continue
        row = f[min(480, i//2)]
        for j in range(N):
            v[j] = min(v[j], t+(1000*row[j//2] if j < 960 else 0))
    assert min(v) >= 0
    # 062i can reserve a part for changes lost at small short gaps.
    saved = [slack(30, j)-reserve(j) for j in range(N)]
    assert min(saved) >= 0
    array = [[saved[j]+w*v[j] for j in range(N)] for w in range(5)]

    @lru_cache(None)
    def minimum(a, b, c):
        # The three lower bin indices sum to N, N-1 or N-2. For fixed
        # first and second indices use the cheapest allowed third one.
        z = [min(array[c][max(0, N-2-i):N+1-i]) for i in range(N+1)]
        return min(x + min(y+u for y, u in zip(array[b], z[i:]))
                   for i, x in enumerate(array[a]))

    lower = (-70, 205, 345)
    for a in range(3):
        for d in range(a, 3):
            values = []
            for b, c in product((0, 2), repeat=2):
                price = minimum(*sorted((a+b, b+c, c+d)))
                values.append(price//UNIT-276*(b+c))
            print('Ends', a, d, 'at least', min(values))
            assert min(values) >= max(138*(a+d), lower[a]+lower[d])


def counts(q):
    G = [0]+[k*q[1440//k] for k in range(1, 6)]
    for k in (1, 4, 5):
        low = (3-k)*G[2]+(k-2)*G[3]-G[k]
        print('Half with', k, 'gaps saves', low//UNIT)
        assert low >= (3776 if k == 4 else 5240)*UNIT

    # Penalties for at least one gap below 10, and for two below 10.
    assert G[2]-q[160]-q[1280] >= 5240*UNIT
    assert G[3]-q[160]-2*q[640] >= 2530*UNIT
    assert G[3]-2*q[160]-q[1120] >= 5240*UNIT
    assert 2530 >= 2*345+4*276+2*280

    initial = 60*G[2]+18*(G[3]-G[2])
    assert initial < (3000000+5100)*UNIT
    for e in (0, 6, 7):
        values = []
        for h in range(10):
            p = 18-2*h-(e-4 if e else 0)
            if p < 0:
                continue
            k = p+h+(e != 0)
            assert k >= 8
            upper = (11*k*k+469*k-250)//312
            m = max(0, 4*p+6*h-2*upper)
            gain = (410*p+140*m+412*max(0, m-2*p) +
                    3776*(e != 0)-276*min(p, e))
            values.append(gain)
        print('Exception degree', e, 'gains', values)
        assert min(values) >= 5240
    print('Mean using 5240 millionths', initial-5240*UNIT)


def prove(q, f):
    counts(q)
    angles(q, f)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    import two_holes
    two_holes.run(prove)
