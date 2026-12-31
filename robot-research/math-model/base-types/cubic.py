"""Exact check of the cubic example in 056c. Python 3, no dependencies."""
from itertools import combinations

from profiles import boundary, rows

Z, ONE, R, S = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)
D = (-1, 1, 0)


def negative(x):
    return tuple(-a for a in x)


def product(x, y):
    """Integer triples in the basis 1, r, r² with r³ = 2."""
    z = [0, 0, 0]
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            q, k = divmod(i+j, 3)
            z[k] += a*b*(2**q)
    return tuple(z)


def perpendicular(x, y):
    return tuple(map(sum, zip(*(product(a, b) for a, b in zip(x, y))))) == Z


def parallel(x, y):
    return all(product(a, d) == product(b, c)
               for (a, b), (c, d) in combinations(zip(x, y), 2))


seeds = {
    'e': (ONE, Z, Z),
    'A': (S, R, ONE),
    'B': (negative(S), ONE, R),
    'C': (negative(S), S, D),
    'D': (negative(ONE), R, ONE),
    'E': (negative(ONE), ONE, S),
    'p': (Z, ONE, negative(R)),
    'P': (Z, R, ONE),
    'q': (Z, S, negative(ONE)),
    'Q': (Z, ONE, S),
    'r': (Z, D, negative(S)),
    'R': (Z, S, D),
    's': (Z, ONE, ONE),
}


def system():
    names = [(k, i) for k in seeds for i in range(3)]
    vectors = {1 << j: seeds[k][-i:] + seeds[k][:-i]
               for j, (k, i) in enumerate(names)}

    def vertex(k, i):
        return 1 << names.index((k, i % 3))

    assert len(vectors) == 39
    assert not any(parallel(x, y) for x, y in combinations(vectors.values(), 2))
    g = {v: sum(w for w, y in vectors.items() if perpendicular(x, y))
         for v, x in vectors.items()}
    T = [x | y | z for x, y, z in combinations(g, 3) if g[x] & y and g[x] & z and g[y] & z]
    central = sum(vertex('e', i) for i in range(3))
    bases = {central}
    for i in range(3):
        for k in 'pqr':
            bases.add(vertex('e', i) | vertex(k, i) | vertex(k.upper(), i))
        bases.add(vertex('A', i) | vertex('B', i) | vertex('C', i+1))
        bases.add(vertex('D', i) | vertex('E', i-1) | vertex('s', i+1))
        for kind, word in [('A', 'pqp'), ('B', '-PQ'), ('C', 'rRs'),
                           ('D', 'psP'), ('E', 'qQs')]:
            for j, k in enumerate(word):
                if k != '-':
                    assert g[vertex(kind, i)] & vertex(k, i+j)
    assert bases == set(T) and len(T) == 16
    assert sum(mask.bit_count() for mask in g.values()) == 174
    return g, T, central


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    g, T, central = system()
    assert not any(rows(g, T))
    assert all(any(rows(g, [q for q in T if not q & x])) for x in g)
    assert all(any(rows(g, [q for q in T if q != t])) for t in T)
    kind, types, t = boundary(g, T, central)
    assert kind == [(3, 1)]*3 and t == 6 and len(types) == 24
    print('39 rays, 87 pairs, 16 bases. Ray- and basis-critical.')
    print('Deleting the coordinate axes leaves six bases and all 24 blocked states.')
    extra = [(a, b) for a, b in combinations(g, 2)
             if g[a] & b and not g[a] & g[b]]
    assert len(extra) == 39
    critical = 0
    for a, b in extra:
        h = g.copy()
        h[a] ^= b
        h[b] ^= a
        if any(rows(h, T)):
            critical += 1
    assert critical == len(extra)
    print(critical, 'of the 39 extra pairs are essential individually.')


if __name__ == '__main__':
    main()
