"""The component outside a one-failure selection, through twelve vertices.
Run with Python 3.10+ and nauty geng as in 064c. All vertex sets are bit masks.
"""
from collections import Counter
from itertools import combinations
from subprocess import Popen, PIPE
import sys


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def decode(s):
    """Short graph6, simple undirected graphs on at most 20 vertices."""
    n = s[0]-63
    assert 3 <= n <= 20
    data = iter(((c-63) >> i) & 1 for c in s[1:] for i in reversed(range(6)))
    g = {1 << i: 0 for i in range(n)}
    for y in g:
        for x in bits(y-1):
            if next(data):
                g[x] |= y
                g[y] |= x
    return g


def triangles(g):
    return [x | y | z for x in g for y in bits(g[x] & (x-1))
            for z in bits(g[x] & g[y] & (y-1))]


def matchings(g, need, left):
    """Cover all vertices except possibly some of F. Never pair two axes."""
    if not need:
        yield ()
        return
    x = min(bits(need), key=lambda v: (left & g[v]).bit_count())
    for y in bits(left & g[x]):
        for rest in matchings(g, need & ~(x|y), left & ~(x|y)):
            yield (x|y,) + rest


def extends(g, required, banned):
    if not required:
        return True
    b = min(required, key=lambda x: (x & ~banned).bit_count())
    return any(extends(g, [a for a in required if not a & x], banned | x | g[x])
               for x in bits(b & ~banned))


def forced_off(g, frame, labels):
    """Each label may be on or off independently here, even if some coincide."""
    possible = 0
    for word in range(1 << len(labels)):
        if word & 7 == 7:
            continue
        banned = sum(u for i,u in enumerate(labels) if word >> i & 1)
        need = [frame]+[u for u in labels if u.bit_count() == 2 and not u & banned]
        if not extends(g, need, banned):
            possible |= word
    return [u for i,u in enumerate(labels) if not possible >> i & 1]


def different(g, a, b):
    """Two endpoint sets cannot share a normal at distance one or two."""
    return any(g[x] & (g[y] | y) for x in bits(a) for y in bits(b))


def signs(g, normals, cyclic=False):
    """Necessary dot and determinant signs. All added normals are distinct."""
    g = g.copy()
    extra = []
    for endpoints in normals:
        h = 1 << len(g)
        g[h] = endpoints
        extra.append(h)
        for u in bits(endpoints):
            g[u] |= h
    return consistent(g, extra, cyclic)


def consistent(g, positive, cyclic=True):
    """Orient the specified rays with positive mutual dot products."""
    index, equations = {}, {}

    def add(row):
        while row > 1:
            k = row.bit_length()
            if k not in equations:
                equations[k] = row
                return True
            row ^= equations[k]
        return not row

    def sign(key):
        return index.setdefault(key, 1 << (1+len(index)))

    def det(x,y,p):
        return sign((x,y,p))

    for x,y in combinations(positive,2):
        if not add(sign(x|y)):
            return False
    for x,y in combinations(g,2):
        if not g[x] & y:
            continue
        for a,b in ((x,y),(y,x)):
            for p in bits(g[a] ^ b):
                if not add(1 ^ det(a,b,p) ^ det(a,p,b)):
                    return False
        for p in bits(g[x] ^ y):
            for q in bits(g[y] ^ x):
                dot = 0 if p == q else sign(p|q)
                if not add(1 ^ dot ^ det(x,y,p) ^ det(y,x,q)):
                    return False
    if cyclic:
        for b in triangles(g):
            x,y,z = bits(b)
            if not add(det(x,y,z) ^ det(y,z,x)) or not add(det(x,y,z) ^ det(z,x,y)):
                return False
    return True


def sign_pass(g, pairs):
    if not signs(g, ()):
        return False
    for k in range(len(pairs), 1, -1):
        for subset in combinations(pairs,k):
            if all(different(g,a,b) for a,b in combinations(subset,2)):
                if not signs(g, subset):
                    return False
    return True


# Frame, pairs, other edges. These are labelled as in the hand calculations.
PATTERNS = {
    3: ("abc", "", ""),
    7: ("beg", "ad cf", "af cg dg"),
    10: ("cgj", "fj ae dh bi", "bf ag ah bh ci ei dj"),
    11: ("cgh", "bf ai dj ek", "ae dg ah bi di ej fj bk ck"),
    12: ("gjl", "ag ej dl ch fi bk", "bg ah dh ai ei cj dk ek fl"),
}


def expected(g, pairs):
    f, p, more = PATTERNS[len(g)]
    v = {chr(97+i): 1 << i for i in range(len(g))}
    target = {x: 0 for x in g}
    for a,b in list(combinations(f,2)) + p.split() + more.split():
        target[v[a]] |= v[b]
        target[v[b]] |= v[a]
    marked = {v[a]|v[b] for a,b in p.split()}

    def iso(mapping):
        if len(mapping) == len(g):
            return True
        x = next(u for u in g if u not in mapping)
        for y in target:
            if y in mapping.values() or g[x].bit_count() != target[y].bit_count():
                continue
            if all(bool(g[x] & a) == bool(target[y] & b)
                   and ((x|a) in pairs) == ((y|b) in marked)
                   for a,b in mapping.items()) and iso(mapping | {x:y}):
                return True
        return False

    return iso({})


def test(g, counts):
    n = len(g)
    counts["graphs"] += 1
    frames = triangles(g)
    if len(frames) != 1:
        return
    f = frames[0]
    for pairs in matchings(g, sum(g)^f, sum(g)):
        counts["matched"] += 1
        axes = sum(x for x in bits(f) if extends(g, [p for p in pairs if not p & x],
                                                  g[x] | x))
        if (n >= 8 and axes) or (n > 3 and axes == f) or (axes & sum(pairs)):
            continue
        counts["axes"] += 1
        if n >= 10:
            labels = [p for p in pairs if p & f] + list(bits(f & ~sum(pairs)))
            labels += [p for p in pairs if not p & f]
            assert sum(labels[:3]) & f == f and sum(labels) == sum(g)
            z = forced_off(g, f, labels)
            if n == 10:
                if len(pairs) == 5 and any(p & f for p in z):
                    continue
            elif n == 11 and len(pairs) == 4:
                if any(p & f for p in z) or any(different(g,a,b) for a,b in combinations(z,2)):
                    continue
            elif z:
                continue
        counts["type"] += 1
        if not sign_pass(g, pairs):
            continue
        counts["signs"] += 1
        assert expected(g, pairs)


def main():
    assert __debug__
    geng = sys.argv[1] if len(sys.argv) > 1 else 'geng'
    print('n graphs matched axes type signs')
    for n in range(3,13):
        counts = Counter()
        with Popen([geng, '-cqfd2', str(n)], stdout=PIPE) as prog:
            for line in prog.stdout:
                g = decode(line)
                assert len(g) == n
                test(g, counts)
        assert not prog.returncode
        print(n, *(counts[x] for x in ('graphs','matched','axes','type','signs')), flush=True)
        assert bool(counts["signs"]) == (n in PATTERNS)


if __name__ == '__main__':
    main()
