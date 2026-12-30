"""Four untouched bases through 32 rays, or 38 with no relevant extra pair."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

import axis
from bounds import Box
from examples import CK, H, rotations
from words import A, D, F, R, RTP, T, TP, X, div, inv, mul, physical, placements, primitive
from words import root_choices, signs, words


def regions():
    # The first five N boxes correspond to II through VI of 024c.
    specs = [
        ('N2', -1, (707, 999), (708, 1000)),
        ('N3', -1, (999, 618), (1000, 619)),
        ('N4', -1, (999, 839), (1000, 840)),
        ('N5', -1, (499,), (501,)),
        ('N6', -1, (780,), (781,)),
        ('N7', -1, (800, 553), (804, 557)),
        ('A', 1, (700, 990, 990), (710, 1000, 1000)),
        ('B', 2, (700, 990, 0), (710, 1000, 10)),
        ('C', 2, (990, 0, 0), (1000, 1, 10)),
        ('D', 2, (0, 0, 0), (10, 1, 10)),
        ('E', 2, (0, 0), (1, 10)),
        ('F', 0, (914, 781), (918, 785)),
        ('G', 2, (279, 397), (283, 401)),
        ('H', 2, (498, 331), (502, 335)),
        ('I', 2, (498, 616), (502, 620)),
        ('J', 2, (660, 495, 330), (670, 505, 340))
    ]
    result = {}
    for name, g, lo, hi in specs:
        half = len(lo) == 2-(g < 0)
        if half:
            lo, hi = (0, *lo), (1000, *hi)
        if g < 0:
            lo, hi = (*lo, 0), (*hi, 1000)
        result[name] = Box(g, half, lo, hi, 1000, sharp=True)
    return result


@cache
def quotient(a, b):
    return primitive(div(a, b))


@cache
def together(a, b):
    return primitive(mul(a, b)), quotient(a, b)


def add(box, items, new, budget, reserve, used=0):
    """Insert one word. A pair class stores its line, signed powers and price.

    Classes used earlier within the current word are forbidden for its later visits.
    """
    if not new:
        yield items
        return
    line, z, c = new[0]
    for j, (k, powers, price) in enumerate(items):
        if k != line or price != c or (used >> j) & 1:
            continue
        if all(box.possible(quotient(z, x)) for x in powers):
            merged = items[:j] + ((k, powers | {z}, price),) + items[j+1:]
            yield from add(box, merged, new[1:], budget, reserve, used | (1 << j))
    cost = c + sum(d for _, _, d in items)
    cost += 2*sum(line != p and all(k != p for k, _, _ in items) for p in reserve)
    if cost <= budget:
        pair = line, frozenset((z,)), c
        yield from add(box, items + (pair,), new[1:], budget, reserve, used | (1 << len(items)))


def local(box, valid, cap):
    """Check all choices together on the cheaper orientation of one placement."""
    if any(w[0] == w[-1] == 1 for w, _, _, _ in valid):
        return True
    reserve = (3,) if box.g >= 0 else ()
    rows = []
    for choice in root_choices(box.half):
        row = []
        for w, eq, visits, _ in valid:
            for s in signs(w[0], w[-1], choice):
                steps = visits if s == 1 else tuple((p, inv(z), k) for p, z, k in visits)
                row.append((eq, steps))
        if not row:
            return False
        rows.append(row)
    rows.sort(key=len)

    def visit(pos, items, eqs):
        if pos == len(rows):
            return True
        for eq, steps in rows[pos]:
            if all(box.possible(e) for other in eqs for e in together(eq, other)):
                for added in add(box, items, steps, cap, reserve):
                    if visit(pos+1, added, eqs + (eq,)):
                        return True
        return False

    return visit(0, (), ())


def cover(g, half, boxes):
    depth, cap = (16, 9) if g < 0 else (13, 5)
    tables = [words(g, half, a, t, cap) for a, t in placements(g, half)]
    count = Counter()
    active = (not half, True, g >= 0)
    shifts = list(product(*[(0, 1) if flag else (0,) for flag in active]))

    def descend(lo, w, old):
        hi = tuple(k+1 if flag else w for k, flag in zip(lo, active))
        box = Box(g, half, lo, hi, w)
        kept = []
        for data in old:
            valid = [v for v in data if box.possible(v[1])]
            if not valid or not local(box, valid, cap):
                return
            kept.append(valid)
        if w == 1 << depth:
            matches = [k for k, b in boxes.items() if box.inside(b)]
            assert len(matches) == 1, (g, half, lo, w, matches)
            count[matches[0]] += 1
            return
        for shift in shifts:
            descend(tuple(2*k+s for k, s in zip(lo, shift)), 2*w, kept)

    descend((0, 0, 0), 1, tables)
    return count


def global_states(box):
    """Demand all root choices on every placement and both orientations together."""
    g, half = box.g, box.half
    budget = 19 if g < 0 else 11
    reserve = () if g < 0 else (6, 7)
    cap = budget if g < 0 else budget-2
    rows = []
    for axes, turns in placements(g, half):
        valid = [z for z in words(g, half, axes, turns, cap) if box.possible(z[1])]
        for choice in root_choices(half):
            cheap = set()
            for orient in (0, 1):
                row = set()
                for w, eq, visits, price in valid:
                    for s in signs(w[0], w[-1], choice):
                        option = eq, physical(axes, turns, orient, s, visits)
                        row.add(option)
                        if price <= budget//2:
                            cheap.add(option)
                rows.append(row)
            rows.append(cheap)
    states = set()

    @cache
    def compatible(eq, other):
        return eq == other or all(box.possible(e) for e in together(eq, other))

    def visit(items, rest, eqs):
        if not rest:
            states.add((frozenset(items), eqs))
            return
        rest.sort(key=len)
        for option in rest[0]:
            eq, steps = option
            for added in add(box, items, steps, budget, reserve):
                unresolved = []
                for row in rest:
                    if option in row:
                        continue
                    filtered = {b for b in row if compatible(eq, b[0]) and
                                next(add(box, added, b[1], budget, reserve), None) is not None}
                    if not filtered:
                        break
                    unresolved.append(filtered)
                else:
                    visit(added, unresolved, eqs | {eq})

    visit((), rows, frozenset())
    return states


def exceptional(name, state):
    pairs, eqs = state
    # These equations force t=1/2, and in H also x=1/3. See 024-review.
    if name == 'H':
        assert primitive(mul(T, F)) in eqs
        assert primitive(div(mul(F, X, D), R, T, TP, A)) in eqs
    else:
        assert primitive(div(F, T, TP, TP, RTP, RTP)) in eqs
    r, t, x = Q(2, 3), Q(1, 2), Q(1, 3)
    f = 1+r+r*t
    # In N5 the last six exponents are zero.
    values = (r, t, 1+r, 1+t, 1+r*t, f, x, 1-x, f*t+x*x, f*t+x, f-x, t+x)

    def exact(e):
        return prod(a**k for a, k in zip(values, e))

    assert all(exact(e) == 1 for e in eqs)
    actual = []
    for line, powers, price in pairs:
        squares = set(map(exact, powers))
        assert len(squares) == 1
        actual.append((line, squares.pop(), price))
    return tuple(sorted(actual))


def check():
    boxes = regions()
    counts = Counter()
    for g, half in product((-1, 0, 1, 2), (False, True)):
        counts.update(cover(g, half, boxes))
    assert set(counts) == set(boxes)
    print('box, surviving dyadic cells, final states', flush=True)
    for name, box in boxes.items():
        states = global_states(box)
        print(name, counts[name], len(states), flush=True)
        if name in ('N2', 'N3'):
            axis.check(box, states)
        elif name == 'N5':
            possible = []
            for state in states:
                pairs = exceptional(name, state)
                if any(l < 2 and x == 1 for l, x, _ in pairs) or len(set(pairs)) < len(pairs):
                    continue
                possible.append(pairs)
            assert possible == [tuple(sorted(CK))]
        elif name == 'H':
            assert {exceptional(name, s) for s in states} == set(rotations(H))
        else:
            assert not states, name


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
