"""One further horizontal pair at order 31. See 024e and 024d."""
from collections import Counter
from itertools import product

from sectors import (P, Q, Box, bounds, covering_boxes, descend,
                     refine, tables, words)
from sector_bounds import HALF, both


def classify(boxes):
    counts = Counter()
    for g, half in product(range(3), (False, True)):
        start = (0, 0) if half else (0, 0, 0)
        for cell in descend(g, start, 1, tables(g, half, 5), 13, 5):
            names = [name for name, box in boxes.items() if cell.inside(box)]
            assert len(names) == 1, (g, half, cell.lo, names)
            counts[names[0]] += 1
    print('depth 13 with budget 5', dict(sorted(counts.items())))


def upper_groups(boxes):
    for name in ('A', 'C', 'D', 'E'):
        powers = ((1, 1), (2, 1), (1, 2)) if name == 'E' else ((1, 1),)
        assert not refine(boxes[name], powers, 5), name
    b = refine(boxes['B'], cap=5)
    for name, required in [((P, 0), '1231'), ((Q, 0), '1031'), ((Q, 1), '1031')]:
        assert {w for w in b[name] if w[0]+w[-1] in ('01', '11', '12')} == {required}

    j = refine(boxes['J'], cap=5)
    assert set(j[P, 0]) == {'01', '20132'}
    assert set(j[Q, 1]) == {'031', '1202', '1312', '02131'}
    assert HALF in both(j[Q, 1]['1312'][0], j[Q, 1]['02131'][0])
    assert j[P, 0]['01'][0] == (0,-1,0,0,0,-1,0,0,0,0,0,0)
    expected = {
        '1202': (0,-1,0,-2,-2,1,0,0,0,0,0,0),
        '031': (-2,1,0,-2,0,1,0,2,-2,0,2,0),
        '1312': (0,-1,2,2,0,-1,0,0,2,0,-4,0),
    }
    for word, eq in expected.items():
        assert j[Q, 1][word][0] == eq
    print('boxes A through E and J verified')


def lower_groups(boxes):
    def pairs(box, order, side):
        # Exclude an intrinsic pair at the centre of a palindromic word.
        rows = bounds(box, order, side, cap=6)
        return {(w, c) for w, c in rows
                if ('13031' if order == P else '13231') not in w}

    four = (0, 0, 0, 4)
    f, g, h, i = (boxes[n] for n in ('F', 'G', 'H', 'I'))
    assert pairs(f, P, 0) == {(('031', '031'), four)}
    rows = pairs(f, Q, 0)
    assert rows and all(c[0] >= 2 and c[3] >= 2 for _, c in rows)
    assert pairs(g, P, 0) == {(('031', '031'), four)}
    assert pairs(g, Q, 0) == {(('132', '132'), four)}
    for side in (0, 1):
        assert pairs(i, Q, side) == {(('132', '132'), four),
                                     (('1202', '132'), (1, 0, 2, 2))}

    a, b = pairs(h, Q, 0), pairs(h, Q, 1)
    assert a and b
    assert all(sum(c) >= 4 for _, c in a | b)
    assert all(sum(c[:3]) >= 2 for _, c in a)
    assert all(c[3] >= 4 or sum(c[:3]) >= 3 for _, c in b)
    assert all('1231' in w for w, c in a if c[3] == 2 and sum(c[:3]) <= 3)
    assert all(w == ('031', '1202') for w, c in b if c[3] == 2 and sum(c[:3]) <= 3)
    base, turned = (words(Q, 2, side, True, 6) for side in (0, 1))
    # The first interior letters in 1231 and 1202 use the same X, away from 1.
    z = base['1231'][1][0][1]
    assert z == turned['1202'][1][0][1] and not h.possible(z)
    # Both specified extra-line powers lie strictly below one.
    assert h.compare(base['1231'][1][1][1], True) < 0
    assert h.compare(turned['031'][1][0][1], True) < 0
    print('boxes F through I verified')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    boxes = covering_boxes()
    boxes['J'] = Box(2, (660, 495, 330), (670, 505, 340), 1000, True)
    classify(boxes)
    upper_groups(boxes)
    lower_groups(boxes)
