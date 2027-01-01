"""108. Enumerate the connected incidence graphs left after pruning.

First part (label 0) consists of bases, second (1) of shared rays.
Only edges between parts, and cycles have length at least ten.
"""
from itertools import combinations_with_replacement
import sys


def canonical(shape):
    """Refine the two parts, then individualise in the smallest nontrivial cell."""
    labels, g = shape
    groups = [tuple(i for i, v in enumerate(labels) if v == c) for c in (0, 1)]

    def search(groups):
        while True:
            masks = [sum(1 << j for j in v) for v in groups]
            out = []
            for h in groups:
                if len(h) == 1:
                    out.append(h)
                    continue
                q = {}
                for x in h:
                    code = tuple((g[x] & z).bit_count() for z in masks)
                    q.setdefault(code, []).append(x)
                for tag in sorted(q):
                    out.append(tuple(q[tag]))
            if len(groups) == len(out):
                break
            groups = out
        choices = [(len(v), j) for j, v in enumerate(groups) if len(v) > 1]
        if not choices:
            order = [a for a, in groups]
            return tuple(sum(1 << i for i, y in enumerate(order) if g[x] >> y & 1)
                         for x in order)
        _, j = min(choices)
        return min(search(groups[:j] + [(x,), tuple(y for y in groups[j] if x != y)]
                          + groups[j+1:]) for x in groups[j])

    return tuple(sorted(labels)), search(groups)


def add(shape, x, y, k, j=0):
    """Add k edges from x to y, or from x to a new 2j-cycle if j > 0."""
    h, g = map(list, shape)

    def edge(u, v):
        assert u != v and h[u] != h[v] and not g[u] >> v & 1
        g[u] |= 1 << v
        g[v] |= 1 << u

    def new(u):
        v = len(h)
        h.append(1-h[u])
        g.append(0)
        edge(u, v)
        return v

    for _ in range(k-1):
        x = new(x)
    if j:
        y = new(x)
        x = y
        for _ in range(2*j-1):
            x = new(x)
    edge(x, y)
    return tuple(h), tuple(g)


def cost(shape):
    h, g = shape
    return sum(g[i].bit_count()-1 for i, c in enumerate(h) if c)


def next_shapes(shape, cap):
    h, g = shape
    left = cap-cost(shape)
    if not left:
        return
    free = [i for i, v in enumerate(h) if v or g[i].bit_count() < 3]
    for x, y in combinations_with_replacement(free, 2):
        if x == y and not h[x]:
            continue  # would need two more slots on a basis
        d, seen = 0, 1 << x
        while not seen >> y & 1:
            before = seen
            for i in range(len(h)):
                if before >> i & 1:
                    seen |= g[i]
            assert before != seen
            d += 1
        k = max(1, 10-d)
        if k % 2 != h[x] ^ h[y]:
            k += 1
        # The k-1 internal vertices contribute floor((k-1+h[x])/2) bases.
        while (k-1+h[x]) // 2 + 1 <= left:
            z = add(shape, x, y, k)
            assert cost(z) == cost(shape) + (k-1+h[x]) // 2 + 1
            yield z
            k += 2
    for x in free:
        for j in range(5, left):
            k = 1
            while j + (k-1+h[x]) // 2 + 1 <= left:
                z = add(shape, x, None, k, j)
                assert cost(z) == cost(shape) + j + (k-1+h[x]) // 2 + 1
                yield z
                k += 1


def diagrams(cap):
    shapes = [set() for _ in range(cap+1)]
    for j in range(5, cap+1):
        shapes[j].add(canonical(add(((1,), (0,)), 0, 0, 2*j)))
    for c, group in enumerate(shapes):
        if group:
            print('cost', c, 'diagrams', len(group), file=sys.stderr, flush=True)
        for t in sorted(group):
            yield t
            for z in next_shapes(t, cap):
                shapes[cost(z)].add(canonical(z))


def line(shape):
    h, g = shape
    b = h.count(0)
    assert h == tuple(sorted(h))
    n = h.count(1)
    words = []
    for i in range(b):
        v = [j-b for j in range(b, len(h)) if g[i] >> j & 1]
        assert len(v) in (2, 3)
        if len(v) == 2:
            v.append(n)
            n += 1
        words.append(','.join(map(str, v)))
    assert 3*b-n == cost(shape)
    return ' '.join(['S', str(n), str(b), *words])


if __name__ == '__main__':
    for s in diagrams(int(sys.argv[1])):
        print(line(s))
