"""108. Decide geometry at cost through 13 and check three-colouring through 16."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'projective-incidences'))
from dense import signs
from check_six import canon

A = 'ahi bfg cej aj bi cg de df dh'
Q = 'ajk bik cjm dil ehl fgm ah bg cd ef'


def graph(n, rows):
    g = [0]*n
    for row in rows:
        for i, j in combinations(row, 2):
            assert i != j and not g[i] >> j & 1
            g[i] |= 1 << j
            g[j] |= 1 << i
    return tuple(g)


def parse(line):
    flag, n, t, *w = line.split()
    rows = [tuple(map(int, x.split(','))) for x in w]
    assert flag == 'S' and len(rows) == int(t) and all(len(b) == 3 for b in rows)
    return graph(int(n), rows), rows


def letters(text):
    return graph(ord(max(text))-96, [[ord(c)-97 for c in w] for w in text.split()])


def peel(g):
    """Return the induced 3-core, its indices and an order of reinsertion."""
    cur = (1 << len(g))-1
    order = []
    while cur:
        for i, v in enumerate(g):
            if cur >> i & 1 and (cur & v).bit_count() <= 2:
                order.append(i)
                cur ^= 1 << i
                break
        else:
            break
    ids = [i for i in range(len(g)) if cur >> i & 1]
    core = tuple(sum(((g[i] >> j) & 1) << a for a, j in enumerate(ids)) for i in ids)
    return core, ids, order[::-1]


def three(g):
    """Look for a proper three-colouring."""
    def visit(left, blocked):
        if not left:
            return True
        i = max((i for i in range(len(g)) if left >> i & 1),
                key=lambda i: sum((r >> i) & 1 for r in blocked))
        for j in range(3):
            if not blocked[j] >> i & 1:
                new = blocked[:]
                new[j] |= g[i]
                if visit(left ^ (1 << i), new):
                    return True
        return False

    return visit((1 << len(g))-1, [0, 0, 0])


def product(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def faithful(g, p):
    if len(p) != len(g) or not all(any(v) for v in p):
        return False
    for i, j in combinations(range(len(g)), 2):
        if not any(cross(p[i], p[j])):
            return False
        if bool(g[i] >> j & 1) != (product(p[i], p[j]) == 0):
            return False
    return True


def independent(g, p):
    """Check that the Jacobian has full row rank, by reduction modulo 101."""
    pivots = {}
    for i, j in combinations(range(len(g)), 2):
        if not g[i] >> j & 1:
            continue
        row = [0]*(3*len(p))
        row[3*i:3*i+3] = p[j]
        row[3*j:3*j+3] = p[i]
        for k, a in enumerate(row):
            if a % 101:
                if k not in pivots:
                    c = pow(a, -1, 101)
                    pivots[k] = [c*v % 101 for v in row]
                    break
                row[:] = [(x-a*y) % 101 for x, y in zip(row, pivots[k])]
        else:
            return False
    return True


def starts():
    table = {}
    for row in (HERE/'starts.txt').read_text().splitlines():
        tags, txt = row.split('|')
        g = letters(tags)
        p = [tuple(map(int, x.split(','))) for x in txt.split()]
        assert all(len(v) == 3 for v in p) and faithful(g, p)
        assert independent(g, p)
        table[canon(g)] = g, p
    assert len(table) == 6
    return table


def match(g, h):
    """Find a permutation mapping g into h for a supplied placement."""
    def visit(order):
        i = len(order)
        if i == len(g):
            return order
        for j, mask in enumerate(h):
            if j in order or g[i].bit_count() != mask.bit_count():
                continue
            if all((g[i] >> k & 1) == (mask >> v & 1) for k, v in enumerate(order)):
                result = visit(order+[j])
                if result is not None:
                    return result
        return None

    result = visit([])
    assert result is not None
    return result


def place(g, ids, order, initial, seed=108):
    """Only exact integer checks can accept. Failure to find a witness is an error."""
    rng = Random(seed)
    for _ in range(6):
        u = dict(zip(ids, initial))
        for i in order:
            v = [u[j] for j in u if g[i] >> j & 1]
            assert len(v) <= 2
            if len(v) < 2:
                v.append(tuple(rng.randint(-200, 200) for _ in range(3)))
            z = v[0] if len(v) == 1 else cross(*v)
            d = gcd(*z)
            if not d:
                break
            u[i] = tuple(x // d for x in z)
        else:
            p = [u[j] for j in range(len(g))]
            if faithful(g, p):
                return p
    raise RuntimeError(f'No witness yet for {g}')


def verify(lines):
    table = starts()
    excluded = {canon(letters(A)): 'A', canon(letters(Q)): 'Q'}
    stats = Counter()
    types = Counter()
    for line in lines:
        g, b = parse(line)
        cost = 3*len(b)-len(g)
        assert 5 <= cost <= 16
        core, ids, order = peel(g)
        rgb = three(core)
        if not core:
            stats[cost, 'empty'] += 1
            place(g, ids, order, [])
        elif not signs(core):
            stats[cost, 'sign'] += 1
            stats[cost, 'no RGB'] += int(not rgb)
        else:
            assert rgb
            if cost > 13:
                stats[cost, 'sign passes'] += 1
                continue
            k = canon(core)
            if k in excluded:
                stats[cost, excluded[k]] += 1
            else:
                h, data = table[k]
                p = [data[i] for i in match(core, h)]
                place(g, ids, order, p)
                stats[cost, 'placed'] += 1
                types[list(table).index(k)+1] += 1
    print('cost  total  empty  sign  A  Q  placed  sign-passes-above-13  no-RGB')
    for c in sorted({i for i, _ in stats}):
        row = [stats[c, k] for k in ('empty', 'sign', 'A', 'Q', 'placed', 'sign passes')]
        print(c, sum(row), *row, stats[c, 'no RGB'])
    print('placed by row of starts.txt', sorted(types.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    verify(sys.stdin)
