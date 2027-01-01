"""411 real rays. Six choices miss exactly one of all the geometric bases."""

from collections import Counter
from itertools import combinations

from six_blockers import AXES, CENTRES, FRAME, ORIGIN, ZERO, bits, cross, dot, solve

SHORT = '203'
LONG = '630135150150530135156'


def images(seed):
    for shift in range(3):
        for flips in (0, 3, 5, 6):
            def image(i):
                if i >= 6:
                    return 6 + (i-6+shift) % 3
                group, sign = divmod(i, 2)
                return 2*((group+shift) % 3) + (sign ^ (flips >> group & 1))
            yield tuple(image(int(i)) for i in seed)


def build():
    """Generate coordinates and triples by two projection words."""
    rays = list(CENTRES + AXES)
    required = [FRAME]

    def index(v):
        assert v != ORIGIN
        for i, x in enumerate(rays):
            if cross(v, x) == ORIGIN:
                return i
        rays.append(v)
        return len(rays)-1

    for seed in (SHORT, LONG):
        for w in images(seed):
            x = rays[w[0]]
            for j in w[1:-1]:
                y = cross(rays[j], x)
                x = cross(y, rays[j])
                b = tuple(sorted((j, index(x), index(y))))
                if b not in required:
                    required.append(b)
            assert dot(x, rays[w[-1]]) == ZERO
            if w == tuple(map(int, LONG)):
                assert x == (ZERO, ZERO, (0, 8, 0, 5))
    return rays, required


def verify():
    rays, required = build()
    assert len(rays) == 411 and len(required) == 205
    graph = [0]*len(rays)
    edges = set()
    for i, j in combinations(range(len(rays)), 2):
        assert cross(rays[i], rays[j]) != ORIGIN
        if dot(rays[i], rays[j]) == ZERO:
            edges.add((i, j))
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    full = {(i, j, k) for i, j in edges for k in bits(graph[i] & graph[j]) if j < k}
    assert len(edges) == 867 and set(required) == full
    assert all(i >= 6 or j >= 6 for i, j in edges)
    assert all(i < 6 <= j for i, j, _ in required[1:])
    counts = Counter(i for b in full for i in b)
    assert [counts[i] for i in range(len(rays))] == [34]*6 + [3]*3 + [1]*402

    assert solve(graph, required) is None
    for i in range(len(required)):
        assert solve(graph, required[:i] + required[i+1:]) is not None
    extra = edges - {p for b in full for p in combinations(b, 2)}
    redundant = set()
    for i, j in extra:
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
        if solve(graph, required) is None:
            redundant.add((i, j))
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
    assert len(extra) == 252 and len(redundant) == 24
    for i, j in redundant:
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
    assert solve(graph, required) is None
    print(len(rays), 'rays,', len(edges), 'orthogonalities,', len(full), 'geometric bases')
    print(len(required), 'essential bases,', len(extra-redundant),
          'essential extra orthogonalities')


if __name__ == '__main__':
    verify()
