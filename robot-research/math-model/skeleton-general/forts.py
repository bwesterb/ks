"""Verify the examples of 034d. Integer arithmetic and the Python standard library."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
EXP = ROOT/'experiments'


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def graph(n, edges):
    g = [0]*n
    for i, j in edges:
        assert 0 <= i < j < n and not (g[i] >> j & 1)
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def bases(g):
    return [(i, j, k) for i in range(len(g)) for j in bits(g[i]) if j > i
            for k in bits(g[i] & g[j]) if k > j]


def mask(items):
    return sum(1 << x for x in items)


def colourable(g, removed=None, one=None, zero=None):
    ts = [mask(t) for t in bases(g) if removed not in t]
    chosen = 0 if one is None else 1 << one
    forbidden = 0 if one is None else g[one]
    if zero is not None:
        forbidden |= 1 << zero

    def visit(a, b):
        opts = 0
        least = 4
        for t in ts:
            if t & a:
                continue
            available = t & ~b
            if not available:
                return False
            if available.bit_count() < least:
                opts, least = available, available.bit_count()
        return not opts or any(visit(a | (1 << x), b | g[x]) for x in bits(opts))

    return visit(chosen, forbidden)


def critical(g):
    assert min(map(int.bit_count, g)) >= 3
    assert all((u & v).bit_count() <= 1 for u, v in combinations(g, 2))
    assert set().union(*map(set, bases(g))) == set(range(len(g)))
    assert not colourable(g)
    assert all(colourable(g, removed=i) for i in range(len(g)))


def forced(g, pole, value):
    trial = {'zero': pole} if value else {'one': pole}
    assert colourable(g) and not colourable(g, **trial)
    assert all(colourable(g, removed=x, **trial) for x in range(len(g)) if x != pole)


def close(g, start):
    seen = 0
    known = todo = start
    while todo:
        b = todo & -todo
        adj = g[b.bit_length()-1]
        more = seen & adj & ~known
        known |= more
        todo = (todo ^ b) | more
        seen |= adj
    return known


def cost(g, t):
    all_rays = (1 << len(g))-1
    start = mask(t)
    for k in range(6):
        for x in combinations(bits(all_rays ^ start), k):
            if close(g, start | mask(x)) == all_rays:
                return k
    raise AssertionError('No seed set of size at most five')


def profile(g, expected):
    critical(g)
    result = {t: cost(g, t) for t in bases(g)}
    assert Counter(result.values()) == expected
    print(len(g), 'vertices,', len(result), 'bases, costs', dict(Counter(result.values())))
    return result


# Coordinates in Q(t,u), t^4 = 1 - 2t^2, u^2 = 1 + 6t^2.
# First four entries are coefficients of 1,t,t^2,t^3, last four multiply u.
ZERO = (0,)*8
U = (0,0,0,0,1,0,0,0)
NORM2 = (1,0,6,0)


def quartic(a, b):
    p = [0]*7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    for k in (6, 5, 4):
        p[k-4] += p[k]
        p[k-2] -= 2*p[k]
    return tuple(p[:4])


def add(a, b):
    return tuple(x+y for x, y in zip(a,b))


def times(c, a):
    return tuple(c*x for x in a)


def mul(a, b):
    v = add(quartic(a[:4], b[:4]), quartic(NORM2, quartic(a[4:], b[4:])))
    return v+add(quartic(a[:4], b[4:]), quartic(a[4:], b[:4]))


def dot(x, y):
    a, b, c = map(mul, x, y)
    return add(add(a, b), c)


def orthogonal(v):
    edges = []
    assert all(dot(x,x) != ZERO for x in v)
    for i, j in combinations(range(len(v)), 2):
        x, y = v[i], v[j]
        assert any(mul(x[a], y[b]) != mul(x[b], y[a]) for a, b in combinations(range(3), 2))
        if dot(x, y) == ZERO:
            edges.append((i,j))
    return graph(len(v), edges)


def integers(path):
    return [tuple((a,)+(0,)*7 for a in map(int, line.split()))
            for line in path.read_text().splitlines() if line and not line.startswith('#')]


def rotated(v, axis, c, s, d):
    """Reflect the pole to the first axis, rotate around it, then permute axes."""
    assert c*c+s*s == d*d
    p = v[19]
    assert dot(p,p) == NORM2+(0,)*4
    h = (add(p[0], times(-1, U)), p[1], p[2])
    n = dot(h, h)
    assert n != ZERO
    out = []
    for ray in v:
        r = times(-2, dot(h, ray))
        x, y, z = (add(mul(n, a), mul(r, b)) for a, b in zip(ray,h))
        perm = (times(d, x), add(times(c,y), times(-s,z)), add(times(s,y), times(c,z)))
        out.append(perm[-axis:]+perm[:-axis])
    assert all((v != ZERO) == (i == axis) for i, v in enumerate(out[19]))
    return out


def large_examples():
    v = integers(EXP/'rigidity/moving36-whole.txt')
    moving = profile(orthogonal(v), {2:11, 3:8})
    print('36, bases needing three', sorted(t for t, k in moving.items() if k == 3))

    f0 = json.loads((EXP/'minimal/set20.json').read_text())
    zero = [tuple(tuple(x)+(0,)*4 for x in v) for v in f0['rays']]
    one = integers(EXP/'forced-rays/always-1-on-25.txt')
    g, h = orthogonal(zero), orthogonal(one)
    assert g == graph(20, f0['edges'])
    forced(g, 19, 0)
    forced(h, 16, 1)
    x = rotated(zero, 0, 3, 4, 5)
    joined = orthogonal(x+one[:16]+one[17:])
    index = [20+i-(i>16) if i != 16 else 19 for i in range(25)]
    assert all((joined[i] & ((1 << 20)-1)) == a for i, a in enumerate(g))
    assert all(not (joined[i] >> 20) for i in range(19))
    assert all(((joined[index[i]] >> index[j]) & 1) == (h[i] >> j & 1)
               for i, j in combinations(range(25), 2))
    profile(joined, {3:25})

    y = rotated(zero, 1, 5, 12, 13)
    z = rotated(zero, 2, 8, 15, 17)
    three = orthogonal(x+y+z)
    poles = mask((19,39,59))
    for i in range(60):
        own = g[i%20] << (20*(i//20))
        assert three[i] == (own | (poles ^ (1 << i)) if i%20 == 19 else own)
    critical(three)

    # Base of the recurrence in 034d.
    full, pole = (1 << 20)-1, 1 << 19
    assert all(19 not in t for t in bases(g))
    assert cost(g, (19,)) == 2
    assert all(close(g, pole | mask(t)) != full for t in bases(g))
    for pair in combinations(range(19),2):
        if close(g, pole | mask(pair)) == full:
            assert not (close(g, mask(pair)) & g[19])
    for t in bases(g):
        assert any(close(g, pole | mask(t) | (1 << a)) == full and
                   close(g, mask(t) | (1 << a)) & g[19]
                   for a in range(19) if a not in t)
    # Upper bound, six explicit starts per frame.
    all_rays = (1 << 60)-1
    for t in bases(three):
        if mask(t) == poles:
            seeds = mask((0,5,20,25,40,45))
            assert close(three, poles | seeds) == all_rays
            continue
        i = t[0]//20
        j, k = (i+1)%3, (i+2)%3
        init = mask(t) | mask((20*j,20*j+5,20*j+19,20*k,20*k+5))
        assert any(close(three, init | (1 << a)) == all_rays
                   for a in range(20*i, 20*i+20) if a not in t)
    print('60 vertices,', len(bases(three)), 'bases, all costs six')


def assemble(n, ts, extra):
    edges = [p for t in ts for p in combinations(t,2)]+extra
    g = graph(n, edges)
    assert set(bases(g)) == set(ts)
    return g


def three_connected(g):
    all_v = (1 << len(g))-1
    for pair in combinations(range(len(g)),2):
        available = all_v ^ mask(pair)
        known = todo = available & -available
        while todo:
            x = todo & -todo
            new = g[x.bit_length()-1] & available & ~known
            known |= new
            todo = (todo ^ x) | new
        assert known == available


def obstructed(g, lib, vertices):
    source = ROOT/'lean-unembeddable/Sines/Library/L0.lean'
    row = next(s for s in source.read_text().splitlines() if s.startswith(f'def lib{lib} :'))
    import ast
    edges = ast.literal_eval(row[row.index('['):row.index(']')+1])
    assert len(set(vertices)) == len(vertices) == 10
    assert all(g[vertices[i]] >> vertices[j] & 1 for i,j in edges)


def small_examples():
    ts = [(0,1,14),(0,2,3),(1,4,5),(2,6,7),(3,8,9),(4,10,12),(5,11,13),
          (6,12,16),(7,13,15),(8,10,15),(9,11,16),
          (17,18,19),(20,21,22),(23,24,25),(26,27,28)]
    extra = [(14,18),(14,21),(14,24),(14,27),(15,25),(15,28),
             (16,19),(16,22),(17,20),(23,26)]
    for also, target in [([], {4:14, 5:1}), ([(17,23)], {3:14, 4:1})]:
        g = assemble(29, ts, extra+also)
        result = profile(g, target)
        assert result[0,1,14] == max(target)
        obstructed(g, 1, (3,16,7,10,9,2,12,15,6,8))
        if also:
            three_connected(g)

    ts = [(0,4,17),(1,5,20),(2,6,18),(3,7,19),(8,15,16),(9,21,23),
          (10,21,22),(11,17,22),(11,12,15),(12,19,23),(13,18,23),
          (13,14,16),(14,20,22),(24,25,26),(27,28,29)]
    extra = [(0,25),(0,28),(1,26),(2,3),(4,9),(5,9),(6,10),(7,10),
             (8,21),(9,29),(17,18),(19,20),(24,27)]
    g = assemble(30, ts, extra)
    three_connected(g)
    obstructed(g, 0, (8,11,23,16,22,18,15,21,17,13))
    profile(g, {2:8, 3:7})


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    small_examples()
    large_examples()
