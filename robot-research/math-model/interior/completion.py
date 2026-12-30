"""Identify the equality cases in 047b. All operations are exact."""
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

from compare import equations

DATA = Path(__file__).resolve().parents[2]/'experiments/local-minimality'


def recover(line):
    """Use units of log(2)/2, starting with homogeneous conditions."""
    eq, terms = equations(line)
    octants = list(map(int, line.split()[1]))
    dim = 2*len(octants)
    basis = {}

    def reduce(row):
        row = list(map(Fraction, row))
        for i, v in basis.items():
            if row[i]:
                row = [x-row[i]*y for x, y in zip(row, v)]
        return tuple(row)

    def add(row):
        v = reduce(row)
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            basis[i] = tuple(x/v[i] for x in v)

    for row in eq:
        add(row)
    t = [reduce(row) for row in terms]
    assert len(basis) == dim-1 and len(set(t)) == 1
    k = next(i for i in range(dim) if i not in basis)
    # Both terms of every pair are equal, so each exponent is -log(2).
    scale = -2/t[0][k]
    values = [scale*reduce([int(i == j) for j in range(dim)])[k] for i in range(dim)]
    assert all(v.denominator == 1 for v in values)
    print("Rank", len(basis), "on", dim, "variables")
    result = set()
    for x, c in enumerate(octants):
        a, b = map(int, values[2*x:2*x+2])
        # a = log |y/z|, b = log |z/x| in the chosen units.
        powers = [0, a+b, b]
        result.add(normal(tuple((k-min(powers)+1)*(-1 if i == c else 1)
                                for i, k in enumerate(powers, 1))))
    assert len(result) == len(octants)
    return result


# A nonzero integer d codes sign(d) * sqrt(2) ** (abs(d)-1).
def normal(x):
    first = next(t for t in x if t)
    d = min(abs(t) for t in x if t) - 1
    return tuple((abs(t)-d)*(1 if t*first > 0 else -1) if t else 0 for t in x)


def perpendicular(x, y):
    w = [0, 0]
    for a, b in zip(x, y):
        if a*b:
            h, r = divmod(abs(a)+abs(b)-2, 2)
            w[r] += (1 if a*b > 0 else -1) * (1 << h)
    return w == [0, 0]


def example(name):
    base, *rows = (DATA/(name+'.txt')).read_text().splitlines()
    assert base == '2'
    code = {(0, 0): 0, (1, 0): 1, (0, 1): 2, (2, 0): 3,
            (-1, 0): -1, (0, -1): -2, (-2, 0): -3}
    rays = set()
    for row in rows:
        t = list(map(int, row.split()))
        assert len(t) == 6
        rays.add(normal(tuple(code[q] for q in zip(t[::2], t[1::2]))))
    assert len(rays) == len(rows)
    return rays


def copies(rays):
    for p in permutations(range(3)):
        for f, g in product([-1, 1], repeat=2):
            yield frozenset(normal((r[p[0]], f*r[p[1]], g*r[p[2]])) for r in rays)


def complete(interior):
    rays = set(interior)
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        rays.add(tuple(int(t == i) for t in range(3)))
        for x in interior:
            y = list(x)
            y[i] = 0
            rays.add(normal(y))
            y[j], y[k] = y[k], -y[j]
            rays.add(normal(y))
    return frozenset(rays)


def colourable(rays, orthogonal=perpendicular):
    adj = {x: set() for x in rays}
    for x, y in combinations(rays, 2):
        if orthogonal(x, y):
            adj[x].add(y)
            adj[y].add(x)
    bases = [{x, y, z} for x in rays for y in adj[x] if y < x
             for z in adj[x] & adj[y] if z < y]

    def visit(todo, banned):
        if not todo:
            return True
        options = min((b-banned for b in todo), key=len)
        return any(visit([b for b in todo if x not in b], banned | adj[x])
                   for x in sorted(options))

    return visit(bases, set())


def identify(line):
    root = complete(recover(line))
    for name in ['ck31', 'peres33']:
        standard = example(name)
        if root in set(copies(standard)):
            assert not colourable(root)
            assert all(colourable(root-{v}) for v in root)
            return name
    raise AssertionError("Unexpected completion")


if __name__ == '__main__':
    import sys
    for line in sys.stdin:
        print(identify(line))
