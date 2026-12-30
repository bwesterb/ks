"""Exact tests for the two-terminal bounds of 027f."""
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path

from propagation import positive_definite

assert __debug__
SCALE = 10**8


def lists(k):
    def visit(chain):
        i = len(chain)+2
        if i < k+2:
            for pair in combinations(range(i), 2):
                yield from visit(chain+(pair,))
            return
        for triple in combinations(range(i), 3):
            used = set(triple)
            for j in range(k+1, 1, -1):
                if j not in used:
                    break
                used.update(chain[j-2])
            else:
                yield chain+(triple,)
    yield from visit(())


def code(chain):
    """Forget the order of the triples and which slot was selected."""
    m = len(chain)
    slots = []
    for i, row in enumerate(chain):
        s = [(j,) for j in row]
        if i < m-1:
            s.append(tuple(j+2 for j in range(i+1, m) if i+2 in chain[j]))
        slots.append(s)

    def label(t):
        def new_slot(slot):
            return tuple(sorted(t[r] for r in slot))
        return tuple(tuple(sorted(map(new_slot, slots[t.index(i)-2])))
                     for i in range(2, m+2))

    return min(label(p+q) for p in [(0,1), (1,0)]
               for q in permutations(range(2, m+2)))


def name(chain):
    return '-'.join(''.join(map(str, row)) for row in chain)


def representatives(k):
    seen = set()
    for chain in lists(k):
        key = code(chain)
        if key not in seen:
            seen.add(key)
            yield chain


def verify(chain, nums):
    n = 2*len(chain)+3
    matrix = [[0]*n for _ in range(n)]

    def add(i, j, weight):
        matrix[i][j] += weight
        matrix[j][i] += weight

    def residual(i, group):
        w = next(nums)
        add(i, i, w)
        for j in group:
            add(i, j, -w)

    last = range(n-3, n)
    # Twice the form in the text, then twice again for symmetrisation.
    t = next(nums)
    assert 0 < 9*t < 40*SCALE
    for i in (0,1):
        add(i, i, t)
    for i in last:
        add(i, i, -2*SCALE)
    for r, row in enumerate(chain):
        for j, p in enumerate(row):
            residual(2*r+2+j, [p] if p < 2 else [2*p-2, 2*p-1])
    for r, row in enumerate(chain):
        for j in range(len(row)):
            for k in range(j):
                add(2*r+2+j, 2*r+2+k, next(nums))
    for i in [*range(2, n-3), 0, 1]:
        residual(i, last)
    w = next(nums)
    add(0, 0, w)
    add(1, 1, -w)
    assert next(nums, None) is None
    positive_definite(matrix)


def root():
    def pair(p, t):
        H = p**3/(1-p**2)+4*(1-p)*(t**4-t**3)+3*p*t**2-2*p*t
        D = 4*(1-p)*(4*t**3-3*t**2)+6*p*t-2*p
        return H, D

    assert pair(F(557875,10**6), F(4634,10000))[0] < 0
    H, D = pair(F(557876,10**6), F(4633991,10**7))
    assert H > abs(D)


if __name__ == '__main__':
    root()
    names = [name(c) for c in representatives(2)]
    assert names == ['01-01-023', '01-02-023', '01-02-123']
    rows = iter((Path(__file__).parent /
                 'terminals.txt').read_text().splitlines())
    for k in (1, 2, 3):
        print('selections', k, 'lists', len(list(lists(k))),
              'classes', len(list(representatives(k))))
    for chain in representatives(3):
        if name(chain) in ('01-01-02-134', '01-02-13-134'):
            continue
        key, *weights = next(rows).split()
        assert key == name(chain)
        verify(chain, map(int, weights))
        print(key, weights[0])
    assert next(rows, None) is None
