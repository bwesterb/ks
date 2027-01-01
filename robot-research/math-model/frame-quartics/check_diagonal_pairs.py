"""Matching and full triple checks for the four diagonals."""
from functools import lru_cache
from itertools import combinations as choose


def bits(a):
    while a:
        i = a & -a
        yield i.bit_length()-1
        a -= i


def near(g, mask):
    out = mask
    for i in bits(mask):
        out |= g[i]
    return out


def far(g):
    """For each i, larger vertices at distance at least four."""
    all_bits = (1 << len(g))-1
    out = []
    for i in range(len(g)):
        s = 1 << i
        for _ in range(3):
            s = near(g, s)
        out.append(all_bits & ~s & -(2 << i))
    return out


def key(g):
    """Relabel each component by refinement and individualisation."""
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
        for j,c in enumerate(cells):
            if c.bit_count() > 1:
                return min(component(cells[:j]+[1 << i, c ^ (1 << i)]+cells[j+1:])
                           for i in bits(c))
        return tuple(sum(1 << j for j,c in enumerate(cells)
                         if g[b.bit_length()-1] & c) for b in cells)

    left = (1 << len(g))-1
    parts = []
    while left:
        c = left & -left
        while near(g, c) != c:
            c = near(g, c)
        left ^= c
        parts.append(component([c]))
    return tuple(sorted(parts))


def search(n, p):
    pairs = tuple(3 << (2*i) for i in range(p))
    seen = set()
    bare = visits = 0

    def add_triangles(g, ctx):
        nonlocal bare, visits
        k = key(g)
        if k in seen:
            return
        seen.add(k)
        f = far(g)
        for i in range(n):
            for j in bits(f[i]):
                for h in bits(f[i] & f[j]):
                    t = (1 << i) | (1 << j) | (1 << h)
                    z = list(g)
                    for u in (i,j,h):
                        z[u] |= t ^ (1 << u)
                    add_triangles(tuple(z), ctx+(t,))
        if 0 in g:
            return
        bare += 1
        rows = []

        def selections(ones, forbidden):
            for c in ctx:
                if not (ones & c):
                    for i in bits(c & ~forbidden):
                        selections(ones | (1 << i), forbidden | g[i])
                    return
            rows.append(ones)
        selections(0, 0)

        @lru_cache(None)
        def contacts(h):
            nonlocal visits
            visits += 1
            if (n,p) == (10,4):
                # Here only graphs with at least two missing pairs matter.
                missing = sum(not (near(h,a) & b) for a,b in choose(pairs,2))
                if missing < 2:
                    return
            avail = far(h)
            best = None
            for row in rows:
                if any(h[i] & row for i in bits(row)):
                    continue
                choices = [(i,j) for i in bits(row) for j in bits(avail[i] & row)]
                if not choices:
                    return
                if best is None or len(choices) < len(best):
                    best = choices
            assert best, (n,p,h)
            for i,j in best:
                z = list(h)
                z[i] |= 1 << j
                z[j] |= 1 << i
                contacts(tuple(z))
        contacts(g)
        contacts.cache_clear()

    add_triangles(tuple(1 << (i^1) if i < 2*p else 0 for i in range(n)), pairs)
    return bare, visits


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(3,12):
        end = n//2 if n <= 9 else 4 if n == 10 else 1
        results = [search(n,p) for p in range(end+1)]
        print(n, end, *(sum(x) for x in zip(*results)))


if __name__ == "__main__":
    main()
