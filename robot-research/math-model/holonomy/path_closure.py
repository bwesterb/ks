"""Path supports, closed subsets and proper labellings for note 060i."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

from six_paths import bits, closure, colours, cubic, distance, graph, six

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'skeleton-general'))
import forts


def closed(g):
    """List each closed subset once, in increasing order of new generators."""
    # The graph G in forts.py uses indices. The keys in g are powers of two.
    adj = tuple(g[1 << j] for j in range(len(g)))

    def visit(s, lo):
        yield s
        for i in range(lo, len(g)):
            v = 1 << i
            if s & v:
                continue
            t = forts.close(adj, s | v)
            if (t & ~s) & (v-1):
                continue
            yield from visit(t, i+1)

    yield from visit(0, 0)


def contact_pairs(g, bases):
    return {x | y for f, h in combinations(bases, 2) if not f & h
            for x in bits(f) for y in bits(h & g[x])}


def paths_within(g, bs, c):
    return all(distance(g, bs, x, y) is not None for x, y in combinations(c, 2))


def four(g, s, base):
    """Fix the three colours of one basis and use a fourth as needed."""
    def visit(left, c):
        if not left:
            yield c
            return
        x = min(bits(left), key=lambda x: sum(not g[x] & a for a in c))
        for i, a in enumerate(c):
            if not g[x] & a:
                yield from visit(left ^ x, c[:i]+(a | x,)+c[i+1:])

    yield from visit(s ^ base, tuple(bits(base))+(0,))


def cyclic(g, c):
    """Does some directed cycle run repeatedly round the four labels?"""
    for order in permutations(c[1:]):
        if order[0] > order[-1]:
            continue
        row = (c[0],) + order
        left = sum(c)
        while left:
            old = left
            for i, a in enumerate(row):
                nxt = row[(i+1) % 4] & left
                for x in bits(a & left):
                    if not g[x] & nxt:
                        left ^= x
            if left == old:
                return True
    return False


def peres(g, s, bs):
    count = bad = 0
    for c in four(g, s, bs[0]):
        count += 1
        if paths_within(g, bs, c):
            bad += 1
            assert cyclic(g, c)
    assert (count, bad) == (21632, 56)


def classify(g, bases):
    u = sum(g)
    n = len(g)
    freq = Counter()
    trials = []
    sizes = Counter()
    for s in closed(g):
        sizes[s.bit_count()] += 1
        if s == u:
            continue
        bs = [f for f in bases if not f & ~s]
        if len(bs) < 4:
            continue
        e = len(contact_pairs(g, bs))
        freq[len(bs), e] += 1
        if e >= 6:
            trials.append((s, bs))
    assert sizes[n] == 1
    print(n, 'closed', sum(sizes.values()), 'largest proper',
          sorted(sizes)[-2], 'at least 4 bases', sorted(freq.items()))
    if n == 33:
        for s, bs in trials:
            assert s.bit_count() == 17 and len(bs) == 8
            peres(g, s, bs)
    return sum(sizes.values()), trials


def bowties(g, bases):
    edges = contact_pairs(g, bases)
    assert len(edges) == 40
    exceptions = Counter()
    for s in closed(g):
        if s == sum(g):
            continue
        e = {xy for xy in edges if not xy & ~s}
        if len(e) < 6:
            continue
        full = [f for f in bases if not f & ~s and
                all(x | y in e for x, y in combinations(bits(f), 2))]
        assert len(e) == 6 and len(full) == 2 and full[0] & full[1]
        exceptions[s.bit_count()] += 1
    print('CK31, at least six pairs', exceptions)
    assert sum(exceptions.values()) == 10


def moving():
    raw = forts.integers(forts.EXP / 'rigidity/moving36-whole.txt')
    adj = forts.orthogonal(raw)
    forts.critical(adj)
    g = {1 << i: m for i, m in enumerate(adj)}
    return g, [forts.mask(t) for t in forts.bases(adj)], [tuple(x[0] for x in r) for r in raw]


def octants(rays, w):
    # Quaternion with scalar last, ignoring overall scale.
    x, y, z, t = w
    frame = ((x*x-y*y-z*z+t*t, 2*(x*y-z*t), 2*(x*z+y*t)),
             (2*(x*y+z*t), y*y-x*x-z*z+t*t, 2*(y*z-x*t)),
             (2*(x*z-y*t), 2*(y*z+x*t), z*z-x*x-y*y+t*t))

    def dot(u, v):
        return sum(a*b for a, b in zip(u, v))

    assert all(not dot(a, b) for a, b in combinations(frame, 2))
    c = [0]*4
    for i, ray in enumerate(rays):
        a, b, d = (dot(row, ray) for row in frame)
        assert a*b*d
        c[int(a*b < 0)+2*int(b*d < 0)] |= 1 << i
    return c


def check_moving(g, bases, rays, trials):
    for w, expected in ((4, [30, 33, 33]), (5, [])):
        c = octants(rays, (0, 1, 3, w))
        assert paths_within(g, bases, c)
        answers = sorted(s.bit_count() for s, bs in trials
                         if paths_within(g, bs, [a & s for a in c]))
        print('last coordinate', w, 'proper supports', answers)
        assert answers == expected

    # Test the v-deletion version. Close all mandatory pivots together.
    # In this example the closure always supports all six paths.
    counts = Counter()
    for v in g:
        for c in colours(g, bases, v):
            m = v
            for _, forced in six(g, bases, v, c):
                m |= forced
            s = closure(g, m)
            counts[s.bit_count()] += 1
            bs = [b for b in bases if not b & ~s]
            for i, j in combinations(c, 2):
                assert distance(g, bs, i & s, j & s) is not None
                assert distance(g, [b for b in bs if not b & v],
                                j & s & ~g[v], i & s & ~g[v], g[v]) is not None
    print('deletions', counts)
    assert counts == {30: 60, 33: 16, 36: 10}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for system, n_closed, n_trials in (('ck31', 1669, 0), ('peres33', 4847, 3),
                                       ('cubic39', 15298, 0), ('moving36', 10513, 3)):
        if system == 'moving36':
            g, bases, rays = moving()
        else:
            g, bases, _ = cubic.system() if system == 'cubic39' else graph(system)
        total, trials = classify(g, bases)
        assert (total, len(trials)) == (n_closed, n_trials)
        if system == 'ck31':
            bowties(g, bases)
        if system == 'moving36':
            check_moving(g, bases, rays, trials)
