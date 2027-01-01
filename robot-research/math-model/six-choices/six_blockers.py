"""A 177-ray obstruction with six stars. Integer arithmetic, no dependencies."""

from collections import Counter
from itertools import combinations


# The ring Z[t]/(t^4+t^2-1), in increasing powers of t.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
T = (0, 1, 0, 0)
NEG_T = (0, -1, 0, 0)
ORIGIN = (ZERO, ZERO, ZERO)


def mul(a, b):
    x, y, z, w = a
    p, q, r, s = b
    c4 = z*r + y*s + w*q
    c5 = z*s + w*r
    c6 = w*s
    return (x*p + c4 - c6, x*q + y*p + c5, x*r + y*q + z*p - c4 + 2*c6,
            x*s + y*r + z*q + w*p - c5)


def dot(a, b):
    return tuple(map(sum, zip(*(mul(x, y) for x, y in zip(a, b)))))


def cross(a, b):
    def component(i):
        p = mul(a[i-2], b[i-1])
        q = mul(a[i-1], b[i-2])
        return tuple(x-y for x, y in zip(p, q))
    return tuple(map(component, range(3)))


CENTRES = ((ZERO, ONE, T), (ZERO, ONE, NEG_T),
           (T, ZERO, ONE), (NEG_T, ZERO, ONE),
           (ONE, T, ZERO), (ONE, NEG_T, ZERO))
AXES = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
FRAME = (6, 7, 8)


def words():
    """Signed cyclic images, identifying a word and its reverse."""
    result = set()
    for shift in range(3):
        for flips in (0, 3, 5, 6):
            def image(i):
                group, sign = divmod(i, 2)
                return 2*((group+shift) % 3) + (sign ^ (flips >> group & 1))
            for seed in ('203', '2505105152'):
                w = tuple(image(int(i)) for i in seed)
                result.add(min(w, w[::-1]))
    assert Counter(map(len, result)) == {3: 6, 10: 12}
    return sorted(result, key=lambda w: (len(w), w))


def build():
    """Return exact coordinates and the entire list of required bases."""
    rays = list(CENTRES+AXES)
    triples = [FRAME]

    def index(v):
        assert v != ORIGIN
        for i, x in enumerate(rays):
            if cross(v, x) == ORIGIN:
                return i
        rays.append(v)
        return len(rays)-1

    for w in words():
        indices = []
        x = CENTRES[w[0]]
        for j in w[1:-1]:
            c = CENTRES[j]
            y = cross(c, x)
            x = cross(y, c)
            b = tuple(sorted((j, index(x), index(y))))
            if b not in triples:
                triples.append(b)
            indices.append(triples.index(b))
        assert dot(x, CENTRES[w[-1]]) == ZERO
        if len(w) == 10:
            assert indices[0] == indices[-1] and len(set(indices)) == 7
    return rays, triples


def bits(mask):
    while mask:
        v = mask & -mask
        mask ^= v
        yield v.bit_length()-1


def solve(graph, triples, yes=0, no=0):
    """Solve with optional bitmasks of prescribed ones and zeros."""
    masks = [sum(1 << v for v in b) for b in triples]
    for v in bits(yes):
        no |= graph[v]

    def search(rows, on, off):
        if on & off:
            return None
        while True:
            pending = []
            for b in rows:
                if b & on:
                    continue
                u = b & ~off
                if not u:
                    return None
                if u & (u-1) == 0:
                    on |= u
                    off |= graph[u.bit_length()-1]
                    break
                pending.append(u)
            else:
                break
        if not pending:
            return on
        # Branch on the centres and axes before other slots.
        low = min(u & -u for u in pending)
        s = search(pending, on | low, off | graph[low.bit_length()-1])
        if s is not None:
            return s
        return search(pending, on, off | low)

    result = search(masks, yes, no)
    if result is not None:
        assert all((b & result).bit_count() == 1 for b in masks)
        assert all(not graph[i] & result for i in bits(result))
        assert result & yes == yes and not result & no
    return result


def verify():
    rays, triples = build()
    assert len(rays) == 177 and len(triples) == 91
    graph = [0]*len(rays)
    edges = set()
    for i, j in combinations(range(len(rays)), 2):
        assert cross(rays[i], rays[j]) != ORIGIN
        if dot(rays[i], rays[j]) == ZERO:
            edges.add((i, j))
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    full = {(i, j, k) for i, j in edges for k in bits(graph[i] & graph[j]) if j < k}
    assert len(edges) == 387 and len(full) == 103
    assert set(triples) <= full
    assert all(min(b) >= 9 for b in full - set(triples))
    assert all(i >= 6 or j >= 6 for i, j in edges)
    assert all(i < 6 <= j for i, j, _ in triples[1:])
    assert Counter(b[0] for b in triples[1:]) == {i: 15 for i in range(6)}

    assert all(any(v in b for b in triples) for v in range(len(rays)))
    assert solve(graph, triples) is None
    for v in range(len(rays)):
        assert solve(graph, [b for b in full if v not in b], no=1 << v) is not None
    assert max(Counter(i for b in full for i in b).values()) == 15
    for i in range(len(triples)):
        assert solve(graph, triples[:i]+triples[i+1:]) is not None
    patterns = [m for m in range(64) if solve(graph, triples[1:], m, 63 ^ m) is not None]
    assert patterns == [21, 22, 25, 26, 37, 38, 41, 42, 63]

    extra = edges - {p for b in triples for p in combinations(b, 2)}
    redundant = set()
    for i, j in extra:
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
        if solve(graph, triples) is None:
            redundant.add((i, j))
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
    assert len(extra) == 114 and len(redundant) == 24
    for i, j in redundant:
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
    assert solve(graph, triples) is None
    print(len(rays), 'rays,', len(edges), 'orthogonalities,', len(full), 'geometric bases')
    print(len(triples), 'essential required bases and', len(extra-redundant),
          'essential extra orthogonalities')
    print('Centre masks before the missed frame:', patterns)


if __name__ == '__main__':
    verify()
