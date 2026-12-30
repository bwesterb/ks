"""Nonflat inequalities of 048e, using the directed bounds from 046f."""
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'winner-backup'))
from high_profiles import BASE, cheap, geometry, label, profiles, shared
from pressure import A, D, K, UNIT, U, cells, price


@lru_cache(None)
def angles():
    return tuple(cells())


@lru_cache(None)
def tag(ray, q):
    """Ordinary 046f code, or (multiplicity, minimum U difference)."""
    r, b, c = ray
    if r == 2:
        return label(ray)
    assert 3 <= r <= 6 and q in (1, 2)
    z = b + 2*c
    j = 2 if c else int(b > 0)
    j1 = 2 if c else int(b > q-1)
    delta = min(U(r, z, j, m) - U(r-1, z-(q-1), j1, m+q-1)
                for m in range(int(z <= 1), 30-2*r))
    return r, delta


def offer(code, cell, side, mode):
    # All offers are multiplied by 68*60. 60 is divisible by 3,4,5,6.
    if isinstance(code, int):
        return 60*price(code, False, mode, cell, side)
    r, delta = code
    return 68*(60//r)*max(0, delta - cell[2][side])


@lru_cache(None)
def mixed_pair(x, y, mode):
    return min(60*cell[0][mode] + offer(x, cell, i, mode) + offer(y, cell, 1-i, mode)
               for cell in angles() for i in (0, 1)) // (60*68)


@lru_cache(None)
def single_high(x, mode):
    one = min(60*(cell[0][mode] + price('private', True, mode, cell, i))
              + offer(x, cell, 1-i, mode)
              for cell in angles() for i in (0, 1)) // (60*68)
    offers = [(cell[0][mode], 2*cell[1], cell[3][i], offer(x, cell, 1-i, mode))
              for cell in angles() for i in (0, 1)]
    two = min(60*(c+d+17*(max(0, L-b)+max(0, M-a))) + max(v, w)
              for c,L,a,v in offers for d,M,b,w in offers) // (60*68)
    assert 0 <= one <= two
    return one, two


@lru_cache(None)
def pair_costs(tags, budget, mode):
    """Minimum cost for 0,1,... disjoint charged pairs of occurrences."""
    if len(tags) < 2:
        return (0,)
    out = list(pair_costs(tags[1:], budget, mode))
    for j in range(1, len(tags)):
        if j > 1 and tags[j] == tags[j-1]:
            continue
        used = int(isinstance(tags[0], tuple) and isinstance(tags[j], tuple))
        if used > budget:
            continue
        term = mixed_pair(tags[0], tags[j], mode)
        tail = pair_costs(tags[1:j]+tags[j+1:], budget-used, mode)
        for k, cost in enumerate(tail, 1):
            if k == len(out):
                out.append(term+cost)
            else:
                out[k] = min(out[k], term+cost)
    return tuple(out)


def saving(rays, counts, mode):
    tags = [tag(x, 2) for x in rays for _ in range(x[1])]
    h = sum(x[0] > 2 for x in rays)
    budget = (0, 0, 1, 2, 3, 5, 6)[h]
    row = pair_costs(tuple(sorted(tags, key=str)), budget, mode)
    blocks = [tuple(d[mode] for d in D[()])] * counts[0]
    for x in rays:
        a = x[0]-x[1]-x[2]
        if a:
            key = tag(x, 1)
            costs = (tuple(d[mode] for d in D[key,]) if x[0] == 2 else
                     single_high(key, mode))
            blocks.extend([costs] * a)
    for costs in blocks:
        row = tuple(min(row[k-j]+d for j,d in enumerate((0,)+costs)
                        if 0 <= k-j < len(row))
                    for k in range(len(row)+len(costs)))
    assert all(x <= y for x,y in zip(row, row[1:]))
    return row


def local_counts(rays, counts):
    t = sum(counts[1:])
    if sum(c*(2*c+b+r-3) for r,b,c in rays) > counts[3]*(t-1):
        return False
    for i, (_,b,c) in enumerate(rays):
        left = sorted(2*v+u for k,(_,u,v) in enumerate(rays) if k != i and u)
        right = sorted(2*v+u for k,(_,u,v) in enumerate(rays) if k != i and v)
        if len(left) < b or len(right) < 2*c:
            return False
        if sum(left[:b]) + sum(right[:2*c]) > len(rays)-1+2*c:
            return False
    return True


def remaining(rays, counts, p, E):
    """Cases at the proposed upper limit on E surviving both tests."""
    s = saving(rays, counts, 0)
    d = sum(r == 2 and b+c == 2 for r,b,c in rays)
    if d <= 9:
        s1 = saving(rays, counts, 1)
        F = sum((b+2*c)*(122963 if r == 2 else 446582) for r,b,c in rays)
    for M, cost in enumerate(shared(rays, 2*E-p)):
        ends = 2*E-M
        k, H = max(0, 2*p-ends), max(0, ends-2*p)
        if k >= len(s):
            continue
        surplus = A*ends - 129284*H + cost - s[k] - UNIT
        if surplus < 0:
            continue
        if d <= 9:
            mixed = (25*K*ends - 63500*H + 17*cost + 8*(446582*M+F)
                     - 17*s1[k] + 25*48530*(int(d >= 5)+int(d >= 8)))
            if mixed < 25*UNIT:
                continue
        yield M, cost, k, H, surplus


def bonus(n, T, L, rmax):
    if T == 12:
        return int(n == 30 and rmax >= 4)
    if T == 13:
        return 1 + int(L >= 6 or rmax >= 5)
    if T == 14:
        return (int(L >= 4 or rmax >= 5) +
                int(L >= 35-n or rmax >= 6) + int(L >= 8))
    return 0


def run():
    for n in (29, 30):
        for T in (12, 13, 14):
            rows = quick = exact = 0
            for rays, counts, L in profiles(n, T):
                rmax = max(x[0] for x in rays)
                extra = bonus(n, T, L, rmax)
                if not extra or rmax > T-8:
                    continue
                rows += 1
                E = BASE[n][T-11] + L + extra - 1
                p = n-len(rays)
                if not cheap(rays, p, E):
                    continue
                quick += 1
                if not geometry(rays, counts) or not local_counts(rays, counts):
                    continue
                exact += 1
                for v in remaining(rays, counts, p, E):
                    raise AssertionError((n,T,rays,counts,E,v))
            print(n, T, rows, quick, exact, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
