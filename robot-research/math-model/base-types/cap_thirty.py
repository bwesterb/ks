"""Dyadic angular bins for latitude mixtures."""
from bisect import bisect_right
from functools import lru_cache
from math import isqrt

N = 4096
M = 1 << 16
S = 10**12
D = 128
W = 32


@lru_cache(None)
def cos(i):
    """Integer interval for S cos(i π/M)."""
    if not i:
        return S, S
    if 2*i == M:
        return 0, 0
    if 2*i > M:
        a, b = cos(M-i)
        return -b, -a
    a, b = cos(2*i)
    return isqrt(S*(S+a)//2), min(S, isqrt(S*(S+b)//2)+1)


def scores():
    table = [-cos(i)[0] for i in range(M//2+1)]
    assert sorted(table) == table
    rho = isqrt(S*S//2)+1
    def arc(top, bottom):
        if bottom <= 0 or top >= bottom:
            return 0
        y = (-top*S)//bottom
        return bisect_right(table, y)-1
    for i in range(1,W+1):
        plus, minus = [], []
        for j in range(N+1):
            z = isqrt(S*S*j//N)
            w = isqrt(S*S*(D*D-i*i)*(N-j)//N)
            plus.append(arc(D*rho+i*(z+1), w))
            minus.append(arc(D*rho-i*z, w))
        yield [min(a,b)+min(c,d) for a,b,c,d in zip(plus,plus[1:],minus,minus[1:])] + [0]


WEIGHTS = [
    (0, 58, 0, 47, 0, 47, 0, 44,
     0, 40, 0, 47, 0, 50, 0, 40,
     0, 53, 0, 49, 0, 57, 0, 54,
     0, 80, 0, 106, 0, 228, 0, 0),
    (0, 0, 0, 0, 0, 1, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 11897, 0, 19188, 0, 93718,
     0, 1995, 0, 0, 0, 10478, 0, 17113,
     0, 204939, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 640671, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0,
     0, 106383, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 893617, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 12315,
     0, 438912, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 548773, 0, 0, 0, 0),
    (660194, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 339806, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 1, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0),
    (14441, 0, 0, 0, 0, 0, 0, 0,
     0, 18068, 298774, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 243363, 0, 0, 0,
     0, 0, 0, 0, 425355, 0, 0, 0),
    (84950, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 80044, 0, 0, 0, 0, 0,
     0, 0, 0, 35338, 353380, 0, 0, 0,
     0, 0, 0, 0, 446288, 0, 0, 0),
    (93498, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 189463, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 36172, 0, 0, 0,
     0, 0, 0, 0, 680868, 0, 0, 0),
    (108116, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 231703, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 245753, 0, 0, 0,
     0, 0, 0, 0, 414428, 0, 0, 0),
]
SCALE = 10**6
STEP = 16


def bounds(w, table):
    """Integer lower bounds with common scale SCALE."""
    assert len(w) == W and min(w) >= 0 and sum(w) > 0
    p = [sum(a*b for a, b in zip(row, w)) for row in zip(*table)]
    denom = M*sum(w)
    # Pair. Indices sum to at most N/4.
    best = denom
    low = denom
    for i in range(N//4+1):
        low = min(low, p[i])
        best = min(best, low+p[N//4-i])
    pair = SCALE*best//denom
    # Full triple. Largest index k, smallest i, third index in
    # [N-k-i-2, N-k-i], relaxing its relative order if necessary.
    q = [min(p[max(0, j-2):j+1]) for j in range(N+1)]
    full = []
    for k in range(N//3, N+1):
        j = N-k
        a, b = max(0, j-k-2), j//2
        value = p[k] + min(map(int.__add__, p[a:b+1], q[j-b:j-a+1][::-1]))
        full.append(SCALE*value//denom)
    return pair, [min(full[h:h+STEP]) for h in range(0, len(full), STEP)]


def main():
    from itertools import combinations_with_replacement
    table = list(scores())
    assert len(table) == W
    assert all(len(row) == N+1 and min(row) >= 0 for row in table)
    pairs, rates = zip(*(bounds(w, table) for w in WEIGHTS))
    # Four or more marked bases.
    a, f = pairs[0], min(rates[0])
    print('first pair and full scores', a, f)
    assert a >= f and 4*a+2*f > 5*SCALE
    # Exactly three marked bases.
    cols = list(zip(*rates))
    kept = [v for v in set(cols) if not any(
        u != v and all(x <= y for x, y in zip(u, v)) for u in cols
    )]
    print('profiles', len(cols), 'minimal', len(kept))
    score = 6*SCALE
    for u, v, w in combinations_with_replacement(kept, 3):
        value = max(3*a+b+c+d for a,b,c,d in zip(pairs,u,v,w))
        score = min(score, value)
    print('worst total', score)
    assert score > 5*SCALE


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
