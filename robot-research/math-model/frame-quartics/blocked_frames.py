"""Completely blocked bases in 101n. Feed records to blocked_edges."""
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement, permutations
import sys

from star_frames import bits, near, far, key, level


def shapes(n, z, a, b, p):
    """Cover available rays, starting from the p and a matchings."""
    horiz = ((1 << (2*a+b))-1) << (2*p)
    pairs = tuple(3 << (2*i) for i in range(p+a))
    colors = [0]*(2*p)+[1]*(2*a)+[2]*b+[3]*(n-2*p-2*a-b)
    seen = set()

    def triangles(g, tri, half):
        k = key(g, colors)
        if k in seen:
            return
        seen.add(k)
        ctx = pairs+tri
        deg = [sum(t >> i & 1 for t in ctx) for i in range(n)]
        free = sum(1 << i for i in range(n) if deg[i] < 2)
        f = far(g)
        for i in bits(free):
            for j in bits(f[i] & free):
                for h in bits(f[i] & f[j] & free):
                    t = (1 << i) | (1 << j) | (1 << h)
                    hh = half
                    if t & horiz:
                        if (t & horiz).bit_count() != 1:
                            continue
                        x = next(bits(t & horiz))
                        if g[x] & ~horiz:
                            continue
                        u = t & ~horiz
                        if near(g, u) & (horiz | half):
                            continue
                        hh |= u
                    elif (t & half).bit_count() > 1:
                        continue
                    w = list(g)
                    for x in (i, j, h):
                        w[x] |= t ^ (1 << x)
                    yield from triangles(tuple(w), tri+(t,), hh)
        if 0 in deg or p+z+sum(not (t & horiz) for t in tri) < 6:
            return
        if level(ctx, n, horiz):
            yield n, z, a, b, p, g, tri

    g = tuple(1 << (i ^ 1) if i < 2*(p+a) else 0 for i in range(n))
    yield from triangles(g, (), 0)


def profiles(n, z):
    free = n-6+z
    for a in range(free//2+1):
        for b in range(free-2*a+1):
            for p in range((n-2*a-b)//2+1):
                yield from shapes(n, z, a, b, p)


@lru_cache(None)
def locations(n, z, a, p, mode='high'):
    # 101q uses a high pole. In 101zs the pole is low or added
    # temporarily, in which case every fixed mate adds one leaf basis.
    assert mode in ('high', 'low', 'external')
    # A leaf record is (size, m present, status of h slots, free bases).
    # Status 0 extra, 1 mate in own basis, 2 mates in one joint basis.
    grid = []
    statuses = [(0,), (1,)] if z == 1 else [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]
    for r in range(3, 6):
        for c in range(2):
            for st in statuses:
                free = r-c-(1 if st[0] == 2 else sum(st))
                if free >= 0:
                    grid.append((r, c, st, free))
    out = []
    for G in combinations_with_replacement(grid, 3):
        if z == 2:
            if sum(st[0] == 2 for r, c, st, f in G) > 1:
                continue
            if tuple(sorted((r, c, st[::-1], f) for r, c, st, f in G)) < G:
                continue
        k = sum(x[0] for x in G)
        c = sum(x[1] for x in G)
        if a+c > 5:
            continue
        if mode == 'high' and a+c < 3:
            continue
        if mode == 'low' and not 1 <= a+c <= 2:
            continue
        if mode == 'external' and any(r-flag < 3 for r, flag, st, free in G):
            continue
        e0 = sum(x[2].count(0) for x in G)
        for e in range(p+1):
            N = 4+2*k-c+e+e0+n
            if 26 <= N-(mode == 'external') <= 30:
                out.append((G, e, N))
    return out


@lru_cache(None)
def automorphisms(G):
    out = []
    for p in permutations(range(3)):
        for t in range(len(G[0][2])):
            if all(G[p[i]] == (r, c, st[::-1] if t else st, f)
                   for i, (r, c, st, f) in enumerate(G)):
                out.append((p, t))
    return out


def pairperms(sh):
    n, z, a, b, p, g, tri = sh
    tail = [1]*(2*a)+[2]*b+[3]*(n-2*p-2*a-b)

    def label(u):
        return key(g, [4+x for x in u for _ in range(2)]+tail)

    k = label(range(p))
    return [u for u in permutations(range(p)) if label(u) == k]


def best(opt, sym, pi):
    for p, t in sym:
        for u in pi:
            a = []
            seen = [{}, {}, {}]
            for j in u:
                i, k, h = opt[j]
                i = p[i]
                if k == 1:
                    h ^= t
                if k == 2:
                    h = seen[i].setdefault(h, len(seen[i]))
                a.append((i, k, h))
            if a < opt:
                return False
    return True


def options(sh, G, extra, pi):
    """Place each pair at a fixed m, a mate of h, a free mate or an extra."""
    n, z, a, b, p, g, tri = sh
    sym = automorphisms(G)
    horiz = ((1 << (2*a+b))-1) << (2*p)
    half = sum(t & ~horiz for t in tri if t & horiz)
    budget = z+p+sum(not t & horiz for t in tri)-6
    opt = []
    fixed = set()
    free = [[], [], []]
    pairs = tuple(3 << (2*i) for i in range(p))

    def visit(j, left, half, bud):
        if not 0 <= left <= p-j:
            return
        if j == p:
            if best(opt, sym, pi):
                yield tuple(opt)
            return
        t = pairs[j]
        for i, (r, c, st, l) in enumerate(G):
            if j == 0 and any(q[i] < i for q, _ in sym):
                continue
            if left:
                opt.append((i, 3, 0))
                yield from visit(j+1, left-1, half, bud)
                opt.pop()
            if c and bud and (i, 0, 0) not in fixed and not near(g, t) & (half | horiz):
                row = (i, 0, 0)
                opt.append(row)
                fixed.add(row)
                yield from visit(j+1, left, half | t, bud-1)
                opt.pop()
                fixed.remove(row)
            for x, s in enumerate(st):
                row = (i, 1, x)
                if s != 1 or row in fixed:
                    continue
                opt.append(row)
                fixed.add(row)
                yield from visit(j+1, left, half, bud)
                opt.pop()
                fixed.remove(row)
            arr = free[i]
            for h in range(min(l, len(arr)+1)):
                if h == len(arr):
                    arr.append(t)
                    opt.append((i, 2, h))
                    yield from visit(j+1, left, half, bud)
                    opt.pop()
                    arr.pop()
                elif arr[h] and not near(g, t) & arr[h]:
                    old = arr[h]
                    arr[h] = 0
                    opt.append((i, 2, h))
                    yield from visit(j+1, left, half, bud)
                    opt.pop()
                    arr[h] = old

    if budget >= 0:
        yield from visit(0, extra, half, budget)


def restore(sh, G, opt, N):
    n, z, a, b, p, g, tri = sh
    horiz = ((1 << (2*a+b))-1) << (2*p)
    e, d = 0, [1, 2, 3]
    adj = [0]*N
    ban = [0]*N

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def no(i, j):
        assert i != j
        ban[i] |= 1 << j
        ban[j] |= 1 << i

    cur = 4
    H = {}
    full = []
    for s in range(z):
        full.append(tuple(range(cur, cur+3)))
        for i in range(3):
            H[i, s] = cur+i
        cur += 3
    F, W, M, U = {}, {}, {}, {}
    paired = set()
    for i, (r, c, st, l) in enumerate(G):
        if c:
            M[i] = cur
            cur += 1
            full.append((0, d[i], M[i]))
        if st[0] == 2:
            full.append((d[i], H[i, 0], H[i, 1]))
            paired.add(i)
        else:
            for j, mode in enumerate(st):
                if mode == 0:
                    add(d[i], H[i, j])
                else:
                    W[i, j] = cur
                    cur += 1
                    full.append((d[i], H[i, j], W[i, j]))
        for j in range(l):
            F[i, j] = [cur, cur+1]
            U[cur] = U[cur+1] = i
            full.append((d[i], cur, cur+1))
            cur += 2
    head = N-n
    for j, (i, k, t) in enumerate(opt):
        if k == 0:
            x = M[i]
        elif k == 1:
            x = W[i, t]
        elif k == 2:
            x = F[i, t].pop()
        else:
            x = cur
            cur += 1
            U[x] = i
            add(d[i], x)
        full.append((x, head+2*j, head+2*j+1))
    assert cur == head
    for i in range(a):
        full.append((0, head+2*p+2*i, head+2*p+2*i+1))
    for t in tri:
        full.append(tuple(head+q for q in bits(t)))

    # Column 4 is pinned to zero. Columns 1..3 represent the signs
    # of 1-2A_i for the labels with A_i different from one half.
    sign = {}
    columns = 4

    def known(i, j, x=4, y=0):
        i, j = sorted((i, j))
        assert i != j and (i, j) not in sign
        sign[i, j] = x, int(y)
        no(i, j)

    def mark(i, j, neg):
        known(i, j, 4, neg)

    for i, j in choose(range(3), 2):
        mark(d[i], d[j], 1)
    lab = {**U, **{x: i for i, x in M.items()},
           **{x: i for (i, s), x in H.items()},
           **{x: i for (i, s), x in W.items()}}
    for x, i in lab.items():
        for j in range(3):
            if i != j:
                mark(x, d[j], j != (i+1) % 3)
        for j, y in M.items():
            if x != y and (x < y or x not in M.values()):
                mark(x, y, i != j)
    for (i, s), x in H.items():
        mark(0, x, s)
        for (j, t), y in H.items():
            if x >= y or s == t:
                continue
            if i == j:
                if i not in paired:
                    known(x, y, 1+i)
            else:
                mark(x, y, 1)
        for (j, t), y in W.items():
            if i == j:
                if s != t:
                    mark(x, y, 0)
            elif s == t:
                mark(x, y, 1)
            else:
                known(x, y, 1+j)
    for (i, s), x in W.items():
        mark(0, x, 1-s)
        for (j, t), y in W.items():
            if x >= y:
                continue
            if i == j:
                known(x, y, 1+i, 1)
            else:
                mark(x, y, s != t)
    for x, i in U.items():
        no(0, x)
        for s in range(z):
            columns += 1
            for j in range(3):
                y = H[j, s]
                if i != j and columns <= 32:
                    known(x, y, columns)
                else:
                    no(x, y)
            if (i, s) in W:
                if columns <= 32:
                    known(x, W[i, s], columns, 1)
                else:
                    no(x, W[i, s])
    columns = min(columns, 32)
    for i in range(n):
        X = i+head
        if horiz >> i & 1:
            add(e, X)
            for x in lab:
                no(x, X)
        else:
            known(e, X)
        for D in d:
            no(D, X)
        if i < 2*p:
            l, k, h = opt[i//2]
            for (j, s), y in H.items():
                if j == l or k == 1 or j in paired:
                    no(X, y)
            for j, y in M.items():
                if k != 0 or l != j:
                    no(X, y)
    rows = [sum(1 << j for j in t) for t in full]
    record = [N, len(rows), *rows, *adj, *ban, columns, len(sign), 0]
    for (i, j), (x, f) in sign.items():
        record.extend((i, j, x, f))
    return record


def generate(n, z):
    count = [0]*31
    number = 0
    for sh in profiles(n, z):
        number += 1
        _, _, a, b, p, g, tri = sh
        if number % 50 == 0:
            print("profiles", n, z, number, sum(count), file=sys.stderr)
        pi = pairperms(sh)
        for G, e, N in locations(n, z, a, p):
            for opt in options(sh, G, e, pi):
                count[N] += 1
                yield restore(sh, G, opt, N)
    print("available", n, "blocked", z, "profiles", number,
          "records", count[26:], file=sys.stderr)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    z = int(sys.argv[1])
    assert z in (1, 2)
    for n in map(int, sys.argv[2:]):
        assert 4 <= n <= 11
        for record in generate(n, z):
            print(*record)
