"""Stars in 101n with no completely blocked basis. Feed records to box_edges."""
from fractions import Fraction
from itertools import combinations as choose
import sys

from check_diagonal_pairs import bits, near, far


def level(rows, n, horiz):
    """The P values off the horizontal must be nonzero."""
    pivots = {}
    for mask in rows:
        mask &= ~horiz
        v = [Fraction(mask >> i & 1) for i in range(n)]
        for i in range(n):
            q = v[i]
            if not q:
                continue
            if i not in pivots:
                pivots[i] = [x/q for x in v]
                break
            v = [x-q*y for x, y in zip(v, pivots[i])]
    for i in sorted(pivots, reverse=True):
        for j in pivots:
            if j < i:
                q = pivots[j][i]
                pivots[j] = [x-q*y for x, y in zip(pivots[j], pivots[i])]
        if sum(bool(x) for x in pivots[i]) == 1:
            return False
    return True


def key(g, colors):
    """Coloured version of check_diagonal_pairs.key."""
    def component(cells):
        while True:
            new = []
            for block in cells:
                parts = {}
                for i in bits(block):
                    v = tuple((g[i] & c).bit_count() for c in cells)
                    parts[v] = parts.get(v, 0) | (1 << i)
                new.extend(parts[v] for v in sorted(parts))
            if len(new) == len(cells):
                break
            cells = new
        for j, c in enumerate(cells):
            if c.bit_count() > 1:
                return min(component(cells[:j]+[1 << i, c ^ (1 << i)]+cells[j+1:])
                           for i in bits(c))
        a = [b.bit_length()-1 for b in cells]
        return tuple((colors[i], sum(1 << j for j, c in enumerate(cells)
                                     if g[i] & c)) for i in a)

    left = (1 << len(g))-1
    parts = []
    classes = [sum(1 << j for j, x in enumerate(colors) if x == z)
               for z in sorted(set(colors))]
    while left:
        c = left & -left
        while near(g, c) != c:
            c = near(g, c)
        left ^= c
        parts.append(component([s & c for s in classes if s & c]))
    return tuple(sorted(parts))


def cycle():
    """Choose just the nontrivial paths or the whole cycle."""
    e = [(i, (i+1) % 6) for i in range(6)]
    for m in range(64):
        if any(not (m >> ((i-1) % 6) & 1 or m >> ((i+1) % 6) & 1)
               for i in bits(m)):
            continue
        if any(sum(1 << ((d*i+a) % 6) for i in bits(m)) < m
               for d in (1, -1) for a in range(6)):
            continue
        vertices = sorted({v for i in bits(m) for v in e[i]})

        def pair(t):
            return sum(1 << vertices.index(x) for x in t)

        pairs = tuple(pair(e[i]) for i in bits(m))
        links = tuple(pair(t) for t in e if all(x in vertices for x in t))
        yield vertices, pairs, links


def graphs(n, a, b, vertices, pairs, links, p, colors):
    """Place full triangles, then contacts required by independent sets."""
    c = len(vertices)
    ht = c+2*p
    horiz = ((1 << (2*a+b))-1) << ht
    hparts = tuple(3 << (ht+2*i) for i in range(a))
    iso = tuple(3 << (c+2*i) for i in range(p))
    parts = pairs+iso+hparts
    seen = set()

    def triangles(g, ctx):
        k = key(g, colors)
        if k in seen:
            return
        seen.add(k)
        deg = [sum(t >> i & 1 for t in ctx) for i in range(n)]
        free = sum(1 << i for i in range(c, n) if deg[i] < 2)
        f = far(g)
        for i in bits(free):
            for j in bits(f[i] & free):
                for h in bits(f[i] & f[j] & free):
                    t = (1 << i) | (1 << j) | (1 << h)
                    if (t & horiz).bit_count() > 1:
                        continue
                    if t & horiz and any(g[x] & horiz for x in bits(t & ~horiz)):
                        continue
                    z = list(g)
                    for x in (i, j, h):
                        z[x] |= t ^ (1 << x)
                    yield from triangles(tuple(z), ctx+(t,))
        if 0 in deg or sum(not (t & horiz) for t in ctx) < 6:
            return
        if not level(ctx, n, horiz):
            return
        rows = []

        def pick(r, y):
            for t in ctx:
                if not t & r:
                    for i in bits(t & ~y):
                        pick(r | (1 << i), y | g[i])
                    return
            rows.append(r)

        pick(0, 0)
        both = [i for i in range(n) if deg[i] == 2]
        rows.extend(sum(1 << i for i in v) for v in choose(both, len(ctx)-3))
        visited = set()

        def contacts(h):
            if h in visited:
                return
            visited.add(h)
            f = far(h)
            best = None
            for row in rows:
                if any(h[i] & row for i in bits(row)):
                    continue
                choices = []
                for i in bits(row):
                    for j in bits(row & f[i]):
                        if i < c:
                            if j < c or h[j] & ((1 << c)-1):
                                continue
                            if ht <= j < ht+2*a:
                                mate = ht+((j-ht) ^ 1)
                                if h[mate] & ((1 << c)-1):
                                    continue
                        if horiz >> i & 1 and (horiz >> j & 1 or h[j] & horiz):
                            continue
                        if horiz >> j & 1 and h[i] & horiz:
                            continue
                        choices.append((i, j))
                if not choices:
                    return
                if best is None or len(choices) < len(best):
                    best = choices
            if best is None:
                yield h, ctx[len(parts):]
                return
            for i, j in best:
                z = list(h)
                if i < c and horiz >> j & 1 and (vertices[i]+3) % 6 in vertices:
                    other = vertices.index((vertices[i]+3) % 6)
                    if not f[other] >> j & 1 or h[other] & horiz:
                        continue
                    z[other] |= 1 << j
                    z[j] |= 1 << other
                z[i] |= 1 << j
                z[j] |= 1 << i
                yield from contacts(tuple(z))
        yield from contacts(g)

    g = tuple(sum(t ^ (1 << i) for t in links+iso+hparts if t >> i & 1)
              for i in range(n))
    yield from triangles(g, parts)


def profiles(n, negative=False):
    for a in range((n-6)//2+1):
        for b in range(n-6-2*a+1):
            for vertices, pairs, links in cycle():
                if negative and vertices:
                    continue
                c = len(vertices)
                for p in range((n-2*a-b-c)//2+1):
                    colors = (list(range(4, 4+c))+[0]*(2*p)+[1]*(2*a)+
                              [2]*b+[3]*(n-c-2*p-2*a-b))
                    seen = set()
                    for g, ctx in graphs(n, a, b, vertices, pairs, links, p, colors):
                        # Mark the p required isolated pairs with distinct
                        # marker vertices of one new colour.
                        eg = list(g)+[0]*p
                        for i in range(p):
                            eg[c+2*i] |= 1 << (n+i)
                            eg[c+2*i+1] |= 1 << (n+i)
                            eg[n+i] = 3 << (c+2*i)
                        z = key(tuple(eg), colors+[10]*p)
                        if z in seen:
                            continue
                        seen.add(z)
                        yield a, b, vertices, pairs, p, g, ctx


def options(gr, r, left):
    """Match pair blockers with extra, fixed or free mates at the leaves."""
    a, b, vertices, pairs, p, g, tri = gr
    c = len(vertices)
    horiz = ((1 << (2*a+b))-1) << (c+2*p)
    parts = pairs+tuple(3 << (c+2*i) for i in range(p))
    half = sum(t & ~horiz for t in tri if t & horiz)
    for t in tri:
        if t & horiz and any(g[x] & half & ~t for x in bits(t & ~horiz)):
            return
    labs = []
    for t in pairs:
        vs = [vertices[j] for j in bits(t)]
        labs.append(next(i % 3 for i in vs if (i+1) % 6 in vs))
    choices = []
    openings = [[], [], []]

    def visit(j, left, used, half):
        if not 0 <= left <= len(parts)-j:
            return
        if j == len(parts):
            yield tuple(choices)
            return
        t = parts[j]
        for x in ([labs[j]] if j < len(labs) else range(3)):
            # Use interchangeable labels in order of first appearance.
            marked = set(labs) | {v[0] for v in choices}
            if x not in marked and any(r[y] == r[x] and y not in marked
                                       for y in range(x)):
                continue
            if left:
                choices.append((x, 0, 0))
                yield from visit(j+1, left-1, used, half)
                choices.pop()
            if j >= len(labs) and x not in used and not (near(g, t) & (half | horiz)):
                choices.append((x, 1, 0))
                yield from visit(j+1, left, used | {x}, half | t)
                choices.pop()
            arr = openings[x]
            for h in range(min(r[x]-1, len(arr)+1)):
                if h == len(arr):
                    arr.append(t)
                    choices.append((x, 2, h))
                    yield from visit(j+1, left, used, half)
                    choices.pop()
                    arr.pop()
                elif arr[h] and not (near(g, t) & arr[h]):
                    old = arr[h]
                    arr[h] = 0
                    choices.append((x, 2, h))
                    yield from visit(j+1, left, used, half)
                    choices.pop()
                    arr[h] = old

    yield from visit(0, left, set(), half)


def restore(n, gr, r, N, opt, negative=False):
    a, b, vertices, pairs, p, g, tri = gr
    c = len(vertices)
    ht = c+2*p
    head = N-n
    horiz = ((1 << (2*a+b))-1) << ht
    parts = pairs+tuple(3 << (c+2*i) for i in range(p))
    e, d, m, cur = 0, [1, 2, 3], [4, 5, 6], 7
    full = [(e, d[x], m[x]) for x in range(3)]
    groups = {}
    labs = {}
    for i, rs in enumerate(r):
        for j in range(rs-1):
            full.append((d[i], cur, cur+1))
            groups[i, j] = [cur, cur+1]
            labs[cur] = labs[cur+1] = i
            cur += 2
    adj = [0]*N
    ban = [0]*N

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def no(i, j):
        ban[i] |= 1 << j
        ban[j] |= 1 << i

    for j, (i, k, t) in enumerate(opt):
        if k == 1:
            x = m[i]
        elif k == 2:
            x = groups[i, t].pop()
        else:
            x = cur
            cur += 1
            labs[x] = i
            add(d[i], x)
        full.append((x,)+tuple(head+q for q in bits(parts[j])))
    assert cur == head
    for i in range(a):
        full.append((0, head+ht+2*i, head+ht+2*i+1))
    for t in tri:
        full.append(tuple(head+q for q in bits(t)))
    sign = {}

    def known(i, j, x=4, y=0):
        i, j = sorted((i, j))
        assert i != j and (i, j) not in sign
        sign[i, j] = x, int(y)
        no(i, j)

    for i, j in choose(range(3), 2):
        known(d[i], d[j], 4, negative)
        known(m[i], m[j], 4, negative)

    def tau(i, j):
        return 4-(i ^ j), i > j

    for i in range(3):
        for j in range(3):
            if i != j:
                known(m[i], d[j], *tau(i, j))
    # Orient each nonhorizontal blocker positively along its m_i.
    for x, i in labs.items():
        no(0, x)
        for j in range(3):
            known(x, m[j], 4, negative and i != j)
            if i != j:
                known(x, d[j], *tau(i, j))
    for i in range(n):
        X = i+head
        if horiz >> i & 1:
            add(e, X)
            for x in labs:
                no(x, X)
            for x in m:
                no(x, X)
        else:
            known(e, X)
        for j in bits(g[i]):
            add(X, j+head)
        for j in range(3):
            if i < c:
                known(X, d[j], 4, vertices[i] % 2)
            else:
                no(X, d[j])
    rows = [sum(1 << j for j in t) for t in full]
    record = [N, len(rows), *rows, *adj, *ban, 4, len(sign), 0]
    for (i, j), (x, f) in sign.items():
        record.extend((i, j, x, f))
    return record


def generate(n, negative=False):
    count = [0]*31
    number = 0
    for gr in profiles(n, negative):
        number += 1
        # The remaining cases all require the three fixed mates.
        a = gr[0]
        assert n >= 9 and (a == 0 or n == 11)
        if number % 100 == 0:
            print("profiles", n, number, file=sys.stderr)
        for r in [(3, 3, 3), (4, 3, 3), (3, 4, 3), (3, 3, 4)]:
            for N in range(n+1+2*sum(r), 31):
                left = N-n-1-2*sum(r)
                for opt in options(gr, r, left):
                    count[N] += 1
                    yield restore(n, gr, r, N, opt, negative)
    print("available", n, "profiles", number, "records", count[28:], file=sys.stderr)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    negative = sys.argv[1:2] == ["--negative"]
    for n in map(int, sys.argv[1+int(negative):]):
        assert 6 <= n <= 11
        for record in generate(n, negative):
            print(*record)
