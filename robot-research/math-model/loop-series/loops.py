"""Exact integer contractions and independent deletion checks for 083 and 083b."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'tensor-geometry'))
from code_counts import frames


def reorder(ports, order):
    """Table indices after putting the common binary indices first (low bits)."""
    table = [0]
    for v in order:
        add = 1 << ports.index(v)
        table.extend([i + add for i in table])
    return table


def plan(ports):
    todo = dict(enumerate(ports))
    steps = []
    while len(todo) > 1:
        def cost(i, j):
            a, b = set(todo[i]), set(todo[j])
            return len(a ^ b), len(a | b), i, j
        _, _, i, j = min(cost(i, j) for i in todo for j in todo if j < i)
        a, b = todo.pop(i), todo.pop(j)
        common = [x for x in a if x in b]
        left = [x for x in a if x not in b]
        right = [x for x in b if x not in a]
        u = reorder(a, common + left)
        v = reorder(b, common + right)
        index = len(ports)+len(steps)
        steps.append((i, j, u, v, 1 << len(common), index))
        todo[index] = left + right
    assert list(todo.values()) == [[]]
    return steps


def contract(tables, steps, derivatives):
    """Repeatedly sum over shared indices. Reverse pass leaves one table open."""
    a = tables[:]
    for i, j, u, v, w, index in steps:
        assert index == len(a)
        x, y = [a[i][k] for k in u], [a[j][k] for k in v]
        t = []
        for b in range(0, len(v), w):
            for m in range(0, len(u), w):
                total = 0
                for l in range(w):
                    total += x[m+l]*y[b+l]
                t.append(total)
        a.append(t)
    value, = a[-1]
    if not derivatives:
        return value
    adj = [[0]*len(t) for t in a]
    adj[-1] = [1]
    for i, j, u, v, w, index in reversed(steps):
        h = iter(adj[index])
        for b in range(0, len(v), w):
            for m in range(0, len(u), w):
                c = next(h)
                if c:
                    for l in range(w):
                        s, t = u[m+l], v[b+l]
                        adj[i][s] += c*a[j][t]
                        adj[j][t] += c*a[i][s]
    return value, adj[:len(tables)]


def network(n, sites):
    ports = [[] for _ in range(n+len(sites))]
    local = [[] for _ in range(n)]
    k = 0
    for j, site in enumerate(sites):
        for x in site:
            ports[n+j].append(k)
            ports[x].append(k)
            local[x].append(j)
            k += 1
    tables = []
    power = 0
    for i, names in enumerate(ports):
        size = len(names)
        if i < n:
            assert size >= 1
            power += size-1
            weights = [(2**(size-1)+(-1)**d * 2**(size-d))//3
                       for d in range(size+1)]
        else:
            weights = [1, 0, -1, 2][:size+1]
        tables.append([weights[m.bit_count()] for m in range(1 << size)])
    return local, tables, plan(ports), power


def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1


def colourings(n, bases, sites, hole):
    """Every independent set on the deletion hitting all its intact triples."""
    neighbours = [1 << x for x in range(n)]
    for site in sites:
        mask = sum(1 << y for y in site)
        for x in site:
            neighbours[x] |= mask
    triples = [sum(1 << y for y in f) for f in bases if hole not in f]

    def visit(available, selected):
        best = None
        for tri in triples:
            if tri & selected:
                continue
            choices = tri & available
            if not choices:
                return
            if best is None or choices.bit_count() < best.bit_count():
                best = choices
        if best is None:
            if not available:
                yield selected
                return
            best = available & -available
            yield from visit(available ^ best, selected)
        for x in bits(best):
            yield from visit(available & ~neighbours[x], selected | (1 << x))
    yield from visit(((1 << n)-1) ^ (1 << hole), 0)


def verify(n, bases, sites, local, tables, power, adj):
    # Every coefficient at every open ray, independently of the loop expansion.
    k = list(map(len, local))
    signs = Counter()
    masses = []
    total = 0
    for x, row in enumerate(local):
        a = power-(k[x]-1)-len(sites)
        assert a >= 0
        test = [0]*(1 << k[x])
        neighbourhoods = [sum(1 << y for y in sites[i] if y != x) for i in row]
        for s in colourings(n, bases, sites, x):
            total += 1
            # At a site where x is free, the possible bits contribute equally.
            # Sum the products of the factors 3B-1 over both choices.
            prod = [1]
            for i, m in zip(row, neighbourhoods):
                if s & m:
                    prod += [-v for v in prod]
                elif len(sites[i]) == 3:
                    prod += [2*v for v in prod]
                else:
                    prod = [2*v for v in prod]+prod
            amount = 3**a << sum(k[y]-1 for y in bits(s))
            for j, u in enumerate(prod):
                test[j] += u*amount
        assert test == adj[x] and test[0] > 0
        masses.append(Fraction(test[0]*tables[x][0], 1 << power))
        if sum(i < len(bases) for i in row) == 1:
            assert row[0] < len(bases)
            for j in range(1, k[x]):
                v = test[1 | (1 << j)]
                signs[(v > 0)-(v < 0)] += 1
    return total, float(min(masses)), float(max(masses)), dict(signs)


def run(name):
    n, b, e = frames(name)
    local, tables, steps, power = network(n, b+e)
    value, adj = contract(tables, steps, True)
    assert value == 0
    abs_sum = contract([[abs(t) for t in row] for row in tables], steps, False)
    simple = [[t if m.bit_count() <= 2 else 0 for m, t in enumerate(row)]
              for row in tables]
    rings = contract(simple, steps, False)
    print(name, 'absolute', Fraction(abs_sum, 1 << power), float(abs_sum/(1 << power)),
          'rings', Fraction(rings, 1 << power), float(rings/(1 << power)), flush=True)
    print('deletions, min, max, signs', verify(n, b, b+e, local, tables, power, adj), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for key in ('ck31', 'peres33', 'cubic'):
        run(key)
