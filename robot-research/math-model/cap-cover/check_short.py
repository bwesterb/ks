"""Recompute 025d independently, using unbounded integers and no imports from the C++ checker."""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path

M, N, S = 2**14, 2**18, 10**11
W = 2*M


@lru_cache(None)
def cos(k):
    if k == 0:
        return S, S
    if 2*k == M:
        return 0, 0
    if 2*k > M:
        a, b = cos(M-k)
        return -b, -a
    a, b = cos(2*k)
    return isqrt((S+a)*S//2), min(S, isqrt((S+b)*S//2)+1)


# Increasing upper and lower bounds on -cos.
upper = [-cos(i)[0] for i in range(M+1)]
lower = [-cos(i)[1] for i in range(M+1)]
assert sorted(upper) == upper and sorted(lower) == lower
rho = cos(M//4)[1]


def sep(a, b, c, step):
    """Enclose the azimuthal separation using the two extreme ratios."""
    def root(p, q, fallback):
        return isqrt(S*S*p // (p+N*q)) if p+N*q else fallback
    lo = root(a*b, c+step, 0)
    hi = min(S, root((a+step)*(b+step), c, S)+1)
    left = bisect_right(upper, lo)-1
    right = bisect_left(lower, hi)
    assert M//2 <= left <= right <= M
    mid = (left+right)//2
    return mid, right-mid


@lru_cache(None)
def half_widths(q):
    h = [0]
    p, v = isqrt(S*S*q//N), isqrt(S*S*(N-q)//N)
    for r in range(1, 91):
        k = (M*r+180)//360
        diff = S*(cos(k)[0]*p-rho*S)
        denom = cos(M//2-k)[1]*(v+1) if diff >= 0 else cos(M//2-k)[0]*v
        h.append(max(0, bisect_right(upper, diff//denom)-1))
    return h


def segment(a, b, c, e, extra, d, l):
    """H=[a,b], K=[c,e]. Either right endpoint may grow by the same amount."""
    t, u = b-a, e-c
    assert min(t, u, extra) >= 0
    m = min(t*l//20, min(e, b+d)-max(c, a-d))
    if m <= 0:
        return u+extra, ((t, 0), (0, t))

    def transfer(A, B, C, E):
        x = max(C, A-d)
        p = max(A, x-d)
        y = x+m
        q = max(y-d, p+(20*m+l-1)//l)
        assert A <= p < q <= B and C <= x < y <= E
        assert abs(x-p) <= d and abs(y-q) <= d and 20*m <= l*(q-p)
        return p-A, B-q

    return u-m, (transfer(a, b, c, e), transfer(-b, -a, -e, -c)[::-1])


def mode(O, H, az, d, l):
    """Exhaustively try the 4 or 8 orientations in this mode."""
    old = W-2*sum(O)
    n = len(O)
    options = []
    cost = 0
    for i in range(n):
        j = (i+1) % n
        lo, hi = az[i]
        if O[i] and O[j]:
            lo = max(lo, O[i]+O[j])
        if H[i] and H[j]:
            lo = max(lo, H[i]+H[j])
        if lo < max(O[i]+O[j], H[i]+H[j]):
            return W
        c, choices = segment(O[i], lo-O[j], H[i], lo-H[j], hi-lo, d, l)
        cost += c
        options.append(choices)

    best = 0
    for plan in product(*options):
        intervals = [plan[0][0], plan[0][1]]
        for j in range(1,n):
            a,b = plan[j]
            if O[j]:
                intervals.append(a)
            else:
                intervals[-1] += a
            intervals.append(b)
        gain = sum(x-2*d for x in intervals if x>2*d)
        best = max(best, gain)
    assert best <= old
    return old + (20*(cost-best)+l-1)//l


def cost(A, az):
    bound = 0
    for r,s,d,l,w in rows:
        a,b,c = (a[r] for a in A)
        if not s:
            val = W-2*(a+b+c)
        else:
            h = tuple(a[s] for a in A)
            excess = W-2*sum(h)-max(0,W-2*a-2*d)
            val = min(W, W-2*a+(20*excess+l-1)//l)
            for o in [(a,b,c),(a,b,0),(a,b),(a,0)]:
                n = len(o)
                val = min(val, mode(o, h[:n], az[n], d, l))
        assert 0 <= val <= W
        bound += w*val
    return bound


rows = [tuple(map(int, row.split())) for row in
        Path(__file__).with_name('short-weights.txt').read_text().splitlines()]
assert len(rows) == 37
for r,s,d,l,w in rows:
    assert 0 < r <= 90 and w > 0
    assert not s or (r < s <= 90 and d >= 0 and l >= 20)
rows = [(r,s,(M*d+900)//1800,l,w) for r,s,d,l,w in rows]
required = W*sum(row[-1] for row in rows)


def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    visited = accepted = worst = 0
    stack = [(0,0,0,N)]
    while stack:
        x,y,z,t = stack.pop()
        assert 0 <= z <= y <= x < N
        visited += 1
        p,e = sep(x,y,z,t)
        q,f = sep(x,z,y,t)
        az = {2: [(p-e,p+e),(W-p-e,W-p+e)],
              3: [(p-e,p+e),(W-p-q-e-f,W-p-q+e+f),(q-f,q+f)]}
        value = cost([half_widths(v) for v in (x,y,z)], az)
        if 7*value < required:
            accepted += 1
            worst = max(worst,value)
            continue
        assert t > 1, (x,y,z,t,value)
        h = t//2
        for a,b,c in product([0,h], repeat=3):
            i,j,k = x+a,y+b,z+c
            if i>=j>=k and N-(i+j+k) in (h,2*h):
                stack.append((i,j,k,h))
    print(visited, 'nodes,', accepted, 'accepted,', half_widths.cache_info().currsize, 'heights')
    print(7, '*', worst, '<', required)


if __name__ == '__main__':
    main()
