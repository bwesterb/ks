"""Residual graph checks for unequal rectangular boxes."""
from functools import lru_cache

from check_diagonal_pairs import bits, far


def check(n, p, w):
    # p isolated edges, w disjoint paths of two edges, then free vertices.
    pairs = [3 << (2*i) for i in range(p)]
    for i in range(w):
        j = 2*p + 3*i
        pairs.extend((3 << j, 6 << j))
    seen = set()
    bare = visits = exceptions = 0

    def triangles(g, ctx):
        nonlocal bare, visits, exceptions
        if g in seen:
            return
        seen.add(g)
        f = far(g)
        for i in range(n):
            for j in bits(f[i]):
                for k in bits(f[i] & f[j]):
                    t = (1 << i) | (1 << j) | (1 << k)
                    z = list(g)
                    for h in (i, j, k):
                        z[h] |= t ^ (1 << h)
                    triangles(tuple(z), ctx+(t,))
        if 0 in g:
            return
        bare += 1
        rows = [r for r in range(1 << n) if all(r & t for t in ctx)]

        @lru_cache(None)
        def contacts(h):
            nonlocal visits, exceptions
            visits += 1
            if (n, w) == (8, 2):
                start = 2*p
                if (h[start+1] & (56 << start)) or (h[start+4] & (7 << start)):
                    return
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
                assert (n, p, w) == (8, 1, 2)
                # Path endpoints {2,4}, {5,7} paired in disjoint triangles
                # with the isolated-edge ends 0 and 1, respectively.
                assert any(t in ctx and (t ^ 183) in ctx
                           for t in (37, 49, 133, 145))
                exceptions += 1
                return
            for i, j in best:
                z = list(h)
                z[i] |= 1 << j
                z[j] |= 1 << i
                contacts(tuple(z))
        contacts(g)
        contacts.cache_clear()

    graph = tuple(sum(t ^ (1 << i) for t in pairs if t >> i & 1)
                  for i in range(n))
    triangles(graph, tuple(pairs))
    return bare, visits, exceptions


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(3, 9):
        results = [check(n, p, w) for w in range(1, n//3+1)
                   for p in range((n-3*w)//2+1)]
        print(n, *(sum(x) for x in zip(*results)))
