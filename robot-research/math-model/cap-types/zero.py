"""Prescribing a common cap at zero. Enumerate at most nine unmarked vertices."""
from collections import Counter
from itertools import combinations


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def grow(data):
    """Add one vertex, allowing only old neighbours having no common neighbour."""
    seen = {}
    for g in data:
        n = len(g)
        for mask in range(1,1<<n):
            if any(g[x.bit_length()-1] & g[y.bit_length()-1]
                   for x,y in combinations(bits(mask),2)):
                continue
            h = [row | (((mask>>i)&1)<<n) for i,row in enumerate(g)] + [mask]
            colour = [row.bit_count() for row in h]
            for _ in range(2):
                colour = [(colour[i], tuple(sorted(colour[b.bit_length()-1] for b in bits(row))))
                          for i,row in enumerate(h)]
            bucket = seen.setdefault(tuple(sorted(colour)), [])
            if any(isomorphic(h,k,colour,c) for k,c in bucket):
                continue
            bucket.append((h,colour))
            yield h


def isomorphic(h, k, colour, other):
    options = [[j for j,d in enumerate(other) if d == c] for c in colour]
    order = sorted(range(len(h)), key=lambda a:len(options[a]))
    def match(f):
        if len(f) == len(h):
            return True
        i = order[len(f)]
        for j in options[i]:
            if j not in f and all((h[i]>>u & 1) == (k[j]>>v & 1)
                                  for u,v in zip(order,f)):
                if match(f+[j]):
                    return True
        return False
    return match([])


def edges(g):
    return [1<<i | 1<<j for i,j in combinations(range(len(g)),2) if g[i]>>j & 1]


def bad_edges(n, edges):
    """Minimal incompatible sets of binary requirements after requiring every triangle."""
    full = [a|b for a, b, c in combinations(edges, 3) if a^b^c == 0]
    pairs = [e for e in edges if not any(e & h == e for h in full)]
    if not pairs and not full:
        return
    support = {sum(1<<j for j, e in enumerate(pairs) if e & s) for s in range(1<<n)
               if not any(s & e == e for e in edges) and all(s & h for h in full)}
    everything = (1 << len(pairs))-1
    if everything in support:
        return

    # In a simple graph five edges giving even degrees form a cycle.
    bans = set()
    for a, b, c, d, e in combinations(edges, 5):
        if a^b^c^d^e:
            continue
        cycle = (a,b,c,d,e)
        for t in combinations((u for u in cycle if u in pairs), 3):
            if sum(bool(u & v) for u, v in combinations(t, 2)) == 1:
                bans.add(sum(1 << pairs.index(u) for u in t))

    def feasible(m):
        return any(m & s == m for s in support)

    seen = set()

    def visit(m):
        if m in seen or feasible(m):
            return
        seen.add(m)
        for b in bans:
            if b & m == b:
                for i in bits(b):
                    yield from visit(m^i)
                return
        # The remaining masks meet every pentagon condition.
        if all(feasible(m^i) for i in bits(m)):
            yield [e for j, e in enumerate(pairs) if m >> j & 1]
        else:
            for i in bits(m):
                yield from visit(m^i)

    yield from visit(everything)


def can_label(pairs, edges, limit):
    def expand(mask):
        result = mask
        for e in edges:
            if e & mask:
                result |= e
        return result

    far = [expand(expand(e)) for e in pairs]

    def assign(j, groups):
        if j == len(pairs):
            return True
        e = pairs[j]
        for k, g in enumerate(groups):
            if far[j] & g:
                continue
            if any(((g|e) & h).bit_count() >= 2 for h in groups if g != h):
                continue
            if assign(j+1, groups[:k] + [g|e] + groups[k+1:]):
                return True
        return len(groups) < limit and assign(j+1, groups + [e])

    return assign(0, [])


def check():
    expected = [1,1,2,3,8,19,57,186,740]
    data = [[0]]
    for n, count in enumerate(expected, 1):
        outcomes = Counter()
        if n>1:
            data = list(grow(data))
        assert len(data) == count
        for g in data:
            graph = edges(g)
            for pairs in bad_edges(n, graph):
                assert n >= 7
                assert not can_label(pairs, graph, 13-n)
                if n == 7:
                    assert len(graph) == len(pairs) == 7
                    assert all(sum(bool(e & (1<<i)) for e in pairs) == 2 for i in range(7))
                outcomes[len(pairs)] += 1
        print(n, count, sum(outcomes.values()), sorted(outcomes.items()))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def examples():
    # r, pole, 14 rays with the terminals last, bases, extras, number of words.
    yield 3, (19,21,9), [
        (1,0,0), (1,0,-2), (1,1,0), (1,0,1), (0,1,-1), (2,-1,1),
        (1,-1,0), (0,1,0), (1,-1,-1), (1,1,-1), (0,0,1),
        (0,1,1), (2,0,1), (1,2,-1)], 6, 6, 7
    yield 4, (13,-25,-2), [
        (1,0,1), (1,-2,2), (1,0,0), (1,2,0), (1,1,-1), (2,1,0),
        (0,1,0), (2,-1,-2), (0,1,1), (0,0,1),
        (2,-4,-5), (1,4,-1), (2,-1,1), (2,-1,0)], 5, 8, 15
    yield 5, (9,-21,19), [
        (1,0,1), (1,1,0), (2,-1,0), (2,0,-1), (2,1,-2),
        (1,-1,-1), (0,0,1), (1,2,2), (0,1,0),
        (1,2,-1), (1,-1,0), (2,4,-5), (2,-2,1), (1,0,2)], 5, 8, 25
    yield 6, (1,1,-2), [
        (1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,3,4), (3,0,4),
        (4,-4,3), (4,-4,-3),
        (0,4,-3), (25,16,-12), (3,-3,-8), (3,-3,8), (16,25,-12), (4,0,-3)], 7, 1, 25
    yield 7, (0,0,1), [
        (2,0,1), (-1,4,2), (-2,-1,1), (4,-5,3), (4,5,3), (-2,1,1), (-1,-4,2),
        (4,5,-8), (2,-1,3), (1,5,7), (3,0,-4), (1,-5,7), (2,1,3), (4,-5,-8)], 7, 0, 29


def verify():
    for r, p, X, t, e, k in examples():
        assert len(X) == 14
        assert all(dot(x,y)**2 < dot(x,x)*dot(y,y) for x,y in combinations(X, 2))
        assert all(2*dot(p,x)**2 > dot(p,p)*dot(x,x) for x in X[-r:])
        E = [1<<i | 1<<j for i,j in combinations(range(14), 2) if not dot(X[i], X[j])]
        B = [a|b for a,b,c in combinations(E, 3) if a^b^c == 0]
        assert len(B) == t and len(E)-3*t == e
        assert all(any(b & (1<<i) for b in B) for i in range(14))
        types = {s >> (14-r) for s in range(1<<14) if not any(s & a == a for a in E)
                 and all(s & b for b in B)}
        assert 0 not in types and len(types) == k
        if r == 7:
            assert all((1<<i | 1<<((i+1)%7) | 1<<(i+7)) in B for i in range(7))
        print('marks', r, 'bases', t, 'extras', e, 'words', k)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
    verify()
