"""Identify the residual fourteen-interior records over the reals."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

import completion as co
import recover13 as q
from compare import equations

# Signed ordinary integer coordinates in this table (not the encoding in co).
# The plane part of I35 is also used for I33, which lacks two plane rays.
PLANES = {
    (0,0,1), (0,1,0), (1,0,0),
    (0,1,-1), (0,1,1), (1,-1,0), (1,0,-1), (1,0,1), (1,1,0),
    (0,1,-2), (0,1,2), (0,2,-1), (0,2,1), (1,-2,0), (1,0,-2),
    (1,0,2), (1,2,0), (2,-1,0), (2,0,-1), (2,0,1), (2,1,0)
}
I33 = {
    (1,-2,-1), (1,-2,1), (1,-1,-2), (1,-1,-1), (1,-1,1), (1,-1,2),
    (1,1,-1), (1,1,1), (1,1,2), (1,2,-2), (2,-2,-1), (2,1,-1),
    (2,1,1), (2,1,2)
}
I35 = {
    (1,-2,-1), (1,-1,-2), (1,-1,-1), (1,-1,1), (1,-1,2), (1,1,-2),
    (1,1,-1), (1,1,1), (1,2,1), (1,4,-2), (2,-1,-1), (2,-1,1),
    (2,1,1), (2,1,3)
}
OTHER13 = I35 - {(2,1,3)}


def unit_row(i, d):
    return [int(i == j) for j in range(d)]


def fixed_by_index(line, *, distinct=True):
    """Affine elimination in units of log(sqrt(2)). Last column is constant."""
    eq, terms = equations(line)
    d = 2*len(line.split()[1])
    assert len(terms[0]) == d
    pivots = {}

    def reduce_row(v):
        t = list(map(Fraction, v))
        for i, p in pivots.items():
            if t[i]:
                t = [a-t[i]*b for a, b in zip(t, p)]
        return tuple(t)

    def impose(v):
        r = reduce_row(v)
        for i, x in enumerate(r):
            if x:
                assert i < d
                pivots[i] = tuple(y/x for y in r)
                break

    for v in eq:
        impose([*v, 0])
    while True:
        rank = len(pivots)
        forms = [reduce_row([*t, 0]) for t in terms]
        known = {}
        for j, x in enumerate(forms):
            y = forms[j ^ 1]
            if x in known:
                impose([a-b for a, b in zip(y, known[x])])
            known[x] = y
            if x == y:
                impose([*x[:-1], x[-1]+2])
            if not any(x[:-1]) and x[-1] == -2:
                impose([*y[:-1], y[-1]+2])
        if len(pivots) == rank:
            break

    result = {}
    for i, colour in enumerate(line.split()[1]):
        a, b = [reduce_row(unit_row(2*i+j, d+1)) for j in (0, 1)]
        if any(a[:-1]) or any(b[:-1]):
            continue
        # The forms are log |y/z| and log |z/x|.
        exps = [Fraction(0), a[-1]+b[-1], b[-1]]
        assert all(t.denominator == 1 for t in exps)
        v = tuple((int(k-min(exps))+1)*(-1 if j == int(colour) else 1)
                  for j, k in enumerate(exps, 1))
        v = co.normal(v)
        if distinct:
            assert v not in result.values()
        result[i] = v
    return result


def forced(line):
    assert len(line.split()[1]) == 14
    return set(fixed_by_index(line).values())


def code(rays):
    """Encode integer entries that are signed powers of two as in completion."""
    out = set()
    for v in rays:
        assert all(not x or abs(x).bit_count() == 1 for x in v)
        out.add(tuple((1 if x > 0 else -1)*(2*abs(x).bit_length()-1)
                      if x else 0 for x in v))
    return out


TYPES = [(key, list(co.copies({x for x in co.example(key) if all(x)})))
         for key in ('ck31', 'peres33')]
TYPES += [('I34', list(co.copies(q.INTERIOR34))),
          ('I33', list(co.copies(code(I33)))),
          ('other13', list(co.copies(code(OTHER13))))]


def identify(line):
    rays = forced(line)
    for name, candidates in TYPES:
        if any(s <= rays for s in candidates):
            return name
    raise AssertionError((line, sorted(rays)))


def rational(rays):
    return {tuple((c, 0) for c in r) for r in rays}


def interiors(rays):
    return {x for x in rays if all(map(any, x))}


def extra_candidates(r):
    # A new interior lies in a basis with two rays in the old completion.
    possible = {q.cross(x, y) for x, y in combinations(q.complete(r), 2)
                if q.perpendicular(x, y)}
    return interiors(possible) - r


def critical(r):
    """Enumerate all critical subsets of the completion containing r."""
    vertices = sorted(q.complete(r))
    idx = {x: 1 << i for i, x in enumerate(vertices)}
    g = {idx[x]: sum(idx[y] for y in vertices if q.perpendicular(x, y))
         for x in vertices}
    bases = [a | b | c for a, b, c in combinations(g, 3)
             if g[a] & b and g[a] & g[b] & c]

    def visit(todo, off):
        if not todo:
            return True
        options = min((b & ~off for b in todo), key=int.bit_count)
        while options:
            x = options & -options
            if visit([b for b in todo if not b & x], off | g[x]):
                return True
            options -= x
        return False

    def colourable(omit):
        return visit([b for b in bases if not b & omit], 0)

    planes = [idx[x] for x in vertices if x not in r]

    def delete(omit, last):
        choices = [p for p in planes if not p & omit and not colourable(omit | p)]
        if not choices and all(colourable(omit | idx[x]) for x in r):
            yield frozenset(x for x in vertices if not omit & idx[x])
        for p in choices:
            if p > last:
                yield from delete(omit | p, p)

    if not colourable(0):
        yield from delete(0, 0)


def verify_examples():
    for name, r, planes, size, edges, bases in [
        ('I33', I33, PLANES - {(1,2,0), (2,-1,0)}, 33, 78, 17),
        ('I35', I35, PLANES, 35, 81, 19)
    ]:
        v = rational(r | planes)
        g = {x: {y for y in v if q.perpendicular(x, y)} for x in v}
        assert len(v) == size and sum(map(len, g.values())) == 2*edges
        assert sum(len(g[x] & g[y]) for x in v for y in g[x]) == 6*bases
        assert not co.colourable(v, q.perpendicular)
        assert all(co.colourable(v - {x}, q.perpendicular) for x in v)
        print(name, size, 'rays', edges, 'edges', bases, 'bases, critical')

    r = rational(I33)
    assert list(critical(r)) == [rational(I33 | (PLANES - {(1,2,0), (2,-1,0)}))]
    for name, r, count in [('I34', {q.decode(x) for x in q.INTERIOR34}, 21),
                           ('other13', rational(OTHER13), 24)]:
        options = extra_candidates(r)
        assert len(options) == count
        found = [y for x in options for y in critical(r | {x})]
        print(name, count, 'options,', len(found), 'critical with fourteen interiors')
        assert found == ([] if name == 'I34' else [rational(I35 | PLANES)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify_examples()
