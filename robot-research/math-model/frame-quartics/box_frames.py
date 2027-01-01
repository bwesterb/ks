"""Generate rectangular box systems in the four-high exceptional case."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations as choose, permutations, product
import sys

from check_diagonal_pairs import bits, near, far


D = range(4)
PAIRS = tuple(choose(D, 2))


def level(rows, n):
    """The nonzero P values on available rays must sum to pqr per row."""
    pivots = {}
    for mask in rows:
        v = [Fraction(mask >> i & 1) for i in range(n)]+[Fraction(-1)]
        for i in range(n+1):
            q = v[i]
            if not q:
                continue
            if i == n:
                return False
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
            return False  # a required nonzero value is forced to vanish
    return True


def residual(n, parts):
    """Insert full triangles, then edges required by transversals and 096c."""
    seen = set()

    def triangles(g, ctx):
        if g in seen:
            return
        seen.add(g)
        deg = [sum(t >> i & 1 for t in ctx) for i in range(n)]
        f = far(g)
        for i in range(n):
            if deg[i] == 2:
                continue
            for j in bits(f[i]):
                if deg[j] == 2:
                    continue
                for h in bits(f[i] & f[j]):
                    if deg[h] == 2:
                        continue
                    t = (1 << i) | (1 << j) | (1 << h)
                    z = list(g)
                    for v in (i, j, h):
                        z[v] |= t ^ (1 << v)
                    yield from triangles(tuple(z), ctx+(t,))
        if 0 in deg or len(ctx) < 3 or not level(ctx, n):
            return
        rows = [r for r in range(1 << n) if all(r & t for t in ctx) or
                (all(deg[i] >= 2 for i in bits(r)) and r.bit_count() > len(ctx)-3)]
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
                choices = [(i, j) for i in bits(row) for j in bits(f[i] & row)]
                if not choices:
                    return
                if best is None or len(choices) < len(best):
                    best = choices
            if best is None:
                yield h, ctx[len(parts):]
                return
            for i, j in best:
                z = list(h)
                z[i] |= 1 << j
                z[j] |= 1 << i
                yield from contacts(tuple(z))
        yield from contacts(g)

    graph = tuple(sum(t ^ (1 << i) for t in parts if t >> i & 1)
                  for i in range(n))
    yield from triangles(graph, parts)


def image(mask, a):
    return sum(1 << a[i] for i in bits(mask))


def permute(g, a):
    z = [0]*len(g)
    for i, b in enumerate(g):
        z[a[i]] = image(b, a)
    return tuple(z)


def relabellings(n, p, w, u):
    """p isolated edges, w two-edge paths, u isolated singletons."""
    for up in permutations(range(u)):
        for wp in permutations(range(w)):
            for pp in permutations(range(p)):
                for rev in product([0, 1], repeat=w+p):
                    a = []
                    for i, j in enumerate(pp):
                        a.extend((2*j+rev[i], 2*j+1-rev[i]))
                    for i, j in enumerate(wp):
                        k = 2*p+3*j
                        a.extend((k+2*rev[p+i], k+1, k+2-2*rev[p+i]))
                    a.extend(2*p+3*w+j for j in up)
                    for tail in permutations(range(2*p+3*w+u, n)):
                        yield tuple(a)+tail


@lru_cache(None)
def profiles(n, p, w, u):
    edge = [3 << (2*i) for i in range(p)]
    path = [3 << (2*p+3*i+j) for i in range(w) for j in range(2)]
    one = [1 << (2*p+3*w+i) for i in range(u)]
    parts = tuple(one+path+edge)
    maps = list(relabellings(n, p, w, u))
    found = {}
    for g, tri in residual(n, parts):
        if g in found:
            continue
        a = min(maps, key=lambda a: permute(g, a))
        g = permute(g, a)
        if g in found:
            continue
        tri = tuple(image(t, a) for t in tri)
        sym = []
        for a in maps:
            if permute(g, a) == g:
                pi = tuple(parts.index(image(t, a)) for t in parts)
                if pi not in sym:
                    sym.append(pi)
        found[g] = (parts, tri, sym)
    return found


def stars(N, n, p, w, u):
    """r counts bases, S lists doubled normals, d counts free bases."""
    for k in range(12, 16):
        for s in range(7):
            e = N-(4+2*k-s+n)
            if e < 0 or e > p+2*w+2*u or 2*(k-2*s)+e < 2*(u+w):
                continue
            for r in product(range(3, 6), repeat=4):
                if list(r) != sorted(r) or sum(r) != k:
                    continue
                perms = [a for a in permutations(D) if tuple(r[i] for i in a) == r]
                for S in choose(PAIRS, s):
                    d = tuple(r[i]-sum(i in t for t in S) for i in D)
                    if min(d) < 0:
                        continue

                    def moved(a):
                        return tuple(sorted(tuple(sorted((a[i], a[j]))) for i, j in S))

                    if any(moved(a) < S for a in perms):
                        continue
                    yield S, d, e, [a for a in perms if moved(a) == S]


def minimal(opt, u, sym, perms):
    # Entry (i,kind,b) means a blocker at diagonal i, with
    # kind 0 extra, 1 free mate, 2 mate beside a doubled normal.
    parts = [opt[2*j:2*j+2] for j in range(u)]
    parts.extend((v,) for v in opt[2*u:])
    for pi in sym:
        for a in perms:
            moved = []
            names = [{} for _ in D]
            for j in pi:
                for i, kind, b in sorted(parts[j], key=lambda v: a[v[0]]):
                    i = a[i]
                    if kind == 2:
                        b = a[b]
                    if kind == 1:
                        b = names[i].setdefault(b, len(names[i]))
                    moved.append((i, kind, b))
            if moved < opt:
                return False
    return True


def assignments(g, parts, u, w, sym, S, d, e, perms):
    fixed = {(i, j) for t in S for i, j in permutations(t)}
    # Order the blocker slots by occurrence in parts.
    idx = [j for j in range(len(parts)) for _ in range(2 if j < u else 1)]
    opt = []
    opened = [[] for _ in D]
    used = set()

    def visit(pos, left):
        if left > len(idx)-pos or left < 0:
            return
        if pos == len(idx):
            if minimal(opt, u, sym, perms):
                yield tuple(opt)
            return
        j = idx[pos]
        for i in D:
            if not pos and any(a[i] < i for a in perms):
                continue
            if j < u and pos % 2 and i <= opt[-1][0]:
                continue
            if u <= j < u+2*w and (j-u) % 2 and i == opt[-1][0]:
                continue
            if left:
                opt.append((i, 0, -1))
                yield from visit(pos+1, left-1)
                opt.pop()
            for b in range(min(len(opened[i])+1, d[i])):
                if b == len(opened[i]):
                    opened[i].append(j)
                    opt.append((i, 1, b))
                    yield from visit(pos+1, left)
                    opt.pop()
                    opened[i].pop()
                elif opened[i][b] >= 0:
                    h = opened[i][b]
                    if near(g, parts[h]) & parts[j]:
                        continue
                    if j < u and pos % 2:
                        if (opt[2*h][0], opt[2*h+1][0]) == (opt[-1][0], i):
                            continue
                    opened[i][b] = -1
                    opt.append((i, 1, b))
                    yield from visit(pos+1, left)
                    opt.pop()
                    opened[i][b] = h
            if j >= u+2*w:
                for q in D:
                    if (i, q) not in fixed or (i, q) in used:
                        continue
                    used.add((i, q))
                    opt.append((i, 2, q))
                    yield from visit(pos+1, left)
                    opt.pop()
                    used.remove((i, q))

    yield from visit(0, e)


def record(N, n, p, w, u, S, d, g, parts, tri, opt):
    full, holes = [], []
    labels, wing, normal, free = {}, {}, {}, {}
    cur = 4
    for i, j in S:
        m = cur
        cur += 3
        normal[i, j] = m
        wing[i, j] = m+1
        wing[j, i] = m+2
        full.extend(((i, m, m+1), (j, m, m+2)))
        labels[m] = (i, j)
        labels[m+1] = (i,)
        labels[m+2] = (j,)
    for i in D:
        for b in range(d[i]):
            full.append((i, cur, cur+1))
            free[i, b] = [cur, cur+1]
            cur += 2
    k = len(full)
    ix = 0
    for j, t in enumerate(parts):
        ids = []
        for _ in range(2 if j < u else 1):
            i, kind, b = opt[ix]
            ix += 1
            if kind == 2:
                x = wing[i, b]
            elif kind == 1:
                x = free[i, b].pop()
            else:
                x = cur
                cur += 1
                holes.append((i, x))
            labels[x] = (i,)
            ids.append(x)
        full.append(tuple(ids)+tuple(N-n+i for i in bits(t)))
    for t in tri:
        full.append(tuple(N-n+i for i in bits(t)))
    for i, m in enumerate(g):
        for j in bits(m & ((1 << i)-1)):
            holes.append((N-n+i, N-n+j))
    assert cur == N-n and ix == len(opt)
    assert all(len(set(t)) == len(t) == 3 for t in full)

    ban = [0]*N

    def exclude(i, j):
        assert i != j
        ban[i] |= 1 << j
        ban[j] |= 1 << i

    for i in D:
        for j in range(i+1, N):
            if j < 4 or j >= N-n or j in labels and i not in labels[j]:
                exclude(i, j)
    for (i, b), xs in free.items():
        for x in xs:
            for j in D:
                if i != j and tuple(sorted((i, j))) in S:
                    exclude(j, x)

    # Encode negative signs as 1, with each known dot equal to
    # a reserved sign column plus a bit. Column 4 is pinned to zero.
    signs = {}
    relations = []
    columns = 4

    def known(i, j, a=4, f=0):
        if i > j:
            i, j = j, i
        assert i != j and (i, j) not in signs
        signs[i, j] = a, f
        exclude(i, j)

    def det(i, j, h):
        x = (i, j, h, 6-i-j-h)
        return sum(p > q for p, q in choose(x, 2)) % 2

    for i, j in PAIRS:
        known(i, j, i ^ j)
    for (i, j), m in normal.items():
        for h in D:
            if h not in (i, j):
                known(m, h, 4, det(i, j, h))
        for (l, z), x in wing.items():
            if {i, j} == {l, z}:
                continue
            if z not in (i, j):
                known(m, x, 4, det(i, j, z))
            else:
                known(m, x, l ^ z, 1 ^ det(i, j, l))
        for (l, z), x in normal.items():
            if x <= m:
                continue
            common = {i, j} & {l, z}
            if common:
                h = next(iter(common))
                known(m, x, 4, 1 ^ (h == j) ^ (h == z))
    for (i, j), x in wing.items():
        for h in D:
            if h != i:
                known(x, h, 4, int(h != j))
        for (l, z), y in wing.items():
            if x >= y:
                continue
            if i == l:
                known(x, y, 4, 1)
            elif j == l:
                known(x, y, i ^ j, int(i == z))
            elif i == z:
                known(x, y, l ^ z, int(j == l))
        for h in labels:
            if h not in wing.values() and len(labels[h]) == 1 and labels[h][0] in (i, j):
                exclude(x, h)

    for z in range(u):
        h1, h2, U = full[k+z]
        i, j = opt[2*z][0], opt[2*z+1][0]
        l, b = sorted(set(D)-{i, j})
        known(U, i)
        known(U, j, i ^ j)
        known(U, l, columns+1)
        known(U, b, columns+2)
        relations.append((columns+1, columns+2, i ^ l, i ^ b, 0))
        columns += 2
        known(h1, j)
        known(h2, i)
        for m in normal.values():
            for h in (h1, h2, U):
                exclude(m, h)
        for (l, b), x in wing.items():
            if l in (i, j):
                exclude(U, x)
            if {l, b} & {i, j}:
                exclude(h1, x)
                exclude(h2, x)
    for j in range(w):
        U = N-n+2*p+3*j+1
        i, l = opt[2*u+2*j][0], opt[2*u+2*j+1][0]
        a, b = sorted(set(D)-{i, l})
        known(U, i)
        known(U, l, 4, 1)
        columns += 1
        known(U, a, columns)
        known(U, b, columns, 1)

    rows = [sum(1 << i for i in t) for t in full]
    adj = [0]*N
    for i, j in holes:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    out = [N, len(rows), *rows, *adj, *ban, columns, len(signs), len(relations)]
    for (i, j), (a, f) in signs.items():
        out.extend((i, j, a, f))
    for eq in relations:
        out.extend(eq)
    return out


def generate(N):
    assert 26 <= N <= 30
    for n in range(3, N-22):
        for w in range(n//3+1):
            for p in range((n-3*w)//2+1):
                for u in range(1, n-3*w-2*p+1):
                    for S, d, e, perms in stars(N, n, p, w, u):
                        for g, (parts, tri, sym) in profiles(n, p, w, u).items():
                            for opt in assignments(g, parts, u, w, sym, S, d, e, perms):
                                yield record(N, n, p, w, u, S, d, g, parts, tri, opt)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for N in map(int, sys.argv[1:]):
        for row in generate(N):
            print(*row)
