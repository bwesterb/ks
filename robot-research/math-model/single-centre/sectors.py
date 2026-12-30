"""Finite exact checks for 024d. Run python3 -B sectors.py."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from paths import primitive, inv, mul
from sector_bounds import (A, B, C, D, F, HALF, M, N, POWERS, Box, both,
                           factors, r, ratio, scaled, x, y)

P, Q, S = (0, 1, 2), (1, 2, 0), (2, 0, 1)


def parameters(order, g, side):
    i, j, k = order
    u, v = (g+1) % 3, (g+2) % 3
    h = [mul(M[l], inv(N[l])) for l in order]
    d = {
        (0, 1): mul(N[k], F, inv(M[i]), inv(M[j])),
        (0, 2): mul(N[i], N[k], inv(M[i]), inv(M[k])),
        (1, 2): mul(N[i], F, inv(M[j]), inv(M[k]))
    }
    # Undo the explicitly cancelled factors in A, B and D.
    a = mul(A, r) if g != 0 else A
    b = mul(B, r) if g != 0 else B
    z = mul(D, r) if g == 2 else D
    uv = mul(inv(M[u]), inv(M[v]), inv(a))
    ug = mul(inv(M[u]), inv(M[g]), inv(a))
    first = (mul(F, N[g], inv(a)), mul(x, x, N[u], N[v], inv(a)))
    second = (mul(b, b, uv), mul(y, y, N[u], N[v], F, N[g], uv))
    third = (mul(C, C, N[v], N[g], ug), mul(N[u], z, z, F, ug))
    d[order.index(u), 3] = first[g == j and side == 0]
    d[order.index(v), 3] = second[g == j and side == 1]
    d[order.index(g), 3] = third[g == k or (g == j and side == 0)]
    return h, d


@cache
def words(order, g, side, half, cap):
    h, d = parameters(order, g, side)
    data = {}
    for length in range(2, cap+3):
        for seq in product(range(4), repeat=length):
            if (seq[0] == 3 or seq[-1] == 3 or seq > seq[::-1] or
                    any(a == b for a, b in zip(seq, seq[1:]))):
                continue
            word = ''.join(map(str, seq))
            ends = word[0]+word[-1]
            if ends == '02' or (half and ends not in ('01', '11', '12')):
                continue
            # A discount is possible only on the boundary of the word.
            cheap = set()
            if length > 2 and word[:2] in ('02', '20'):
                cheap.add(1)
            if length > 2 and word[-2:] in ('02', '20'):
                cheap.add(length-2)
            cost = 2*(length-2)-len(cheap)+2*('3' not in word)
            if cost > cap:
                continue
            steps = []
            z = h[seq[0]]
            for pos, (a, b) in enumerate(zip(seq, seq[1:]), 1):
                z = mul(z, d[min(a, b), max(a, b)])
                if pos < length-1:
                    if half and b != 3 and order[b] == 0:
                        if pos in cheap or not any(z) or primitive(z) == HALF:
                            break
                    steps.append((b, z, 1 if pos in cheap else 2))
            else:
                data[word] = primitive(mul(z, h[seq[-1]])), tuple(steps)
    return data


def tables(g, half, cap=4):
    return {(order, side): words(order, g, side, half, cap)
            for order in ((P, Q) if half else (P, Q, S))
            for side in range(1+(order[1] == g))}


def choices(table, mixed_sign):
    for word, (eq, steps) in table.items():
        ends = word[0]+word[-1]
        if mixed_sign:
            if ends == '11':
                signs = (1, -1)
            elif ends == '01':
                signs = (mixed_sign,)
            elif ends == '12':
                signs = (-mixed_sign,)
            else:
                continue
        else:
            signs = (1, -1)
        for sign in signs:
            yield word, eq, tuple((b, z if sign == 1 else inv(z), c)
                                  for b, z, c in steps)


def spending(chosen, possible):
    """Lower costs on the four lines for simultaneous signed words."""
    out = []
    for line in range(4):
        items = [(i, z, c) for i, (_, _, steps) in enumerate(chosen)
                 for b, z, c in steps if b == line]

        def pack(pos, used):
            if pos == len(items):
                return 0
            i, z, c = items[pos]
            best = pack(pos+1, used)
            if all(i == j or not possible(ratio(z, w)) for j, w in used):
                best = max(best, c+pack(pos+1, used+[(i, z)]))
            return best

        out.append(max(2 if line == 3 else 0, pack(0, [])))
    return tuple(out)


def fits(table, half, possible, cap=4):
    if any(w[0]+w[-1] == '11' for w in table):
        return True
    lists = [list(choices(table, sign)) for sign in (1, -1)]
    if not half:
        for i in ('0', '2'):
            uniform = {w: v for w, v in table.items() if i in (w[0], w[-1])}
            lists.append(list(choices(uniform, 0)))
    lists.sort(key=len)

    def visit(chosen):
        if len(chosen) >= 2 and sum(spending(chosen, possible)) > cap:
            return False
        if len(chosen) == len(lists):
            return True
        for item in lists[len(chosen)]:
            if all(possible(eq) for _, other, _ in chosen
                   for eq in both(item[1], other)):
                if visit(chosen+[item]):
                    return True
        return False

    return visit([])


def filter_tables(old, box, cap=4):
    kept = {}
    for name, table in old.items():
        passing = {w: v for w, v in table.items() if box.possible(v[0])}
        if not passing:
            return {}
        kept[name] = passing
    if not all(fits(t, box.half, box.possible, cap) for t in kept.values()):
        return {}
    return kept


def descend(g, lo, w, old, depth, cap=4):
    box = Box(g, lo, tuple(a+1 for a in lo), w)
    kept = filter_tables(old, box, cap)
    if not kept:
        return
    if w == 2**depth:
        yield box
        return
    for inc in product(range(2), repeat=len(lo)):
        sub = tuple(a*2+b for a, b in zip(lo, inc))
        yield from descend(g, sub, 2*w, kept, depth, cap)


def refine(box, powers=((1, 1),), cap=4):
    """Prune equations incompatible with the required groups of another order."""
    current = filter_tables(tables(box.g, box.half, cap), box, cap)

    @cache
    def compatible(a, b):
        if a == b:
            return True
        return all(box.possible(primitive(tuple(i*p+j*q*sign for i, j in zip(a, b))))
                   for p, q in powers for sign in (1, -1))

    while current:
        eqs = {eq for t in current.values() for eq, _ in t.values()}
        keep = set()
        for eq in eqs:
            for t in current.values():
                subset = {w: v for w, v in t.items() if compatible(eq, v[0])}
                if not fits(subset, box.half, box.possible, cap):
                    break
            else:
                keep.add(eq)
        if keep == eqs:
            break
        current = {name: {w: v for w, v in t.items() if v[0] in keep}
                   for name, t in current.items()}
        if not all(current.values()):
            return {}
    return current


def bounds(box, order, side, cap=5):
    """All possible lower cost vectors for the two mixed signs at a given budget."""
    t = {w: v for w, v in words(order, box.g, side, True, cap).items()
         if box.possible(v[0])}
    out = set()
    for a, b in product(choices(t, 1), choices(t, -1)):
        cost = spending((a, b), box.possible)
        if sum(cost) <= cap:
            out.add((tuple(sorted((a[0], b[0]))), cost))
    return out


def covering_boxes():
    boxes = {
        'A': Box(1, (700, 990, 990), (710, 1000, 1000), 1000, True),
        'B': Box(2, (700, 990, 0), (710, 1000, 10), 1000, True),
        'C': Box(2, (990, 0, 0), (1000, 1, 10), 1000, True),
        'D': Box(2, (0, 0, 0), (10, 1, 10), 1000, True),
        'E': Box(2, (0, 0), (1, 10), 1000, True),
        'F': Box(0, (914, 781), (918, 785), 1000),
        'G': Box(2, (279, 397), (283, 401), 1000, True),
        'H': Box(2, (498, 331), (502, 335), 1000, True),
        'I': Box(2, (498, 616), (502, 620), 1000, True),
    }
    return boxes


def check():
    for g, w in product(range(3), (2, 5)):
        for i, j, k in product(range(w+1), repeat=3):
            values = factors(g, *(Fraction(z, w) for z in (i, j, k)))
            assert tuple(scaled(g, i, j, k, w)) == tuple(
                v*w**d for v, d in zip(values, POWERS))

    boxes = covering_boxes()
    counts = Counter()
    for g, half in product(range(3), (False, True)):
        start = (0, 0) if half else (0, 0, 0)
        for cell in descend(g, start, 1, tables(g, half), 13):
            names = [name for name, box in boxes.items() if cell.inside(box)]
            assert len(names) == 1, (g, half, cell.lo, names)
            counts[names[0]] += 1
    print('depth 13 survivors', dict(sorted(counts.items())))

    for name in ('A', 'C', 'D', 'E'):
        powers = ((1, 1), (2, 1), (1, 2)) if name == 'E' else ((1, 1),)
        assert not refine(boxes[name], powers), name
    b = refine(boxes['B'])
    for name, required in [((P, 0), '1231'), ((Q, 0), '1031'), ((Q, 1), '1031')]:
        assert {w for w in b[name] if w[0]+w[-1] in ('01', '11', '12')} == {required}
    print('boxes A through E verified')

    four = (0, 0, 0, 4)
    def twice(word, cost=four):
        return ((word, word), cost)

    f, g, h, i = (boxes[n] for n in ('F', 'G', 'H', 'I'))
    assert bounds(f, P, 0) == {twice('031')}
    assert bounds(f, Q, 0) == {twice('102', (2, 0, 0, 2))}
    assert bounds(g, P, 0) == {twice('031')}
    assert bounds(g, Q, 0) == {twice('132')}
    assert bounds(h, Q, 0) == {twice('1231', (0, 0, 2, 2)),
                                (('1202', '1231'), (1, 0, 2, 2)),
                                (('1231', '1302'), (1, 0, 2, 2))}
    assert bounds(h, Q, 1) == {twice('031'), (('031', '1202'), (1, 0, 2, 2))}
    for side in (0, 1):
        assert bounds(i, Q, side) == {twice('132'), (('1202', '132'), (1, 0, 2, 2))}

    def extra_step(box, order, side, word):
        steps = words(order, box.g, side, True, 5)[word][1]
        assert len(steps) == 1 and steps[0][0] == 3
        return steps[0][1]

    for box, one, two in ((g, (P, 0, '031'), (Q, 0, '132')),
                          (i, (Q, 0, '132'), (Q, 1, '132'))):
        first, second = extra_step(box, *one), extra_step(box, *two)
        assert all(not box.possible(eq) for eq in both(first, second))
    print('boxes F through I verified')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
