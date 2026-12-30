"""Verify the five-base source bounds of 027g."""
from pathlib import Path

from five_patterns import edges, orientations, patterns, vertices
from propagation import positive_definite
from terminals import name, representatives

assert __debug__
SCALE = 10**9


def forced(chain):
    H, extra, zero = [], [], []
    for row in chain:
        i = 3*len(H)
        H.append((i, i+1, i+2))
        for j, p in enumerate(row):
            if p < 2:
                zero.append((p, i+j))
            else:
                extra.append((3*p-4, i+j))
    return H, extra, (), zero


def cases():
    for chain in representatives(4):
        yield name(chain), forced(chain)
    for i, (H, extra) in enumerate(patterns()):
        for P in orientations(H, extra):
            yield f'{i}_'+''.join(map(str, P)), (H, extra, P, ())


def eliminate(count, equations):
    """Integer basis for the simultaneous vector equations."""
    forms = [[int(i == j) for j in range(count)] for i in range(count)]
    for left, right in equations:
        row = [a-sum(forms[i][j] for i in right)
               for j, a in enumerate(forms[left])]
        if not any(row):
            continue
        k = next(i for i, x in enumerate(row) if x)
        forms = [[x*row[k]-v[k]*y for j, (x, y) in enumerate(zip(v, row))
                  if j != k] for v in forms]
    return [[(j, x) for j, x in enumerate(v) if x] for v in forms], len(forms[0])


def verify(H, extra, P, zero, mode, nums):
    n = vertices(H)
    pairs = [s for s in H if len(s) == 2]
    full = [s for s in H if len(s) == 3]
    assert len(pairs) == len(P) and mode in (2,3)

    def ix(a, j):
        return a*(n+1)+j

    def pole(a):
        return ix(a, n)

    E = edges(H)+list(extra)
    equations = []
    for a in range(mode):
        for S in full+[t for t, p in zip(pairs, P) if p == a]:
            equations.append((pole(a), [ix(a,j) for j in S]))
    for a, j in zero:
        equations.append((ix(a,j), []))
    if mode == 3:
        equations.extend([(pole(2), [ix(0,0)]), (ix(2,0), [pole(2)])])
        for i, j in E:
            if i == 0 or j == 0:
                equations.append((ix(2,i+j), []))
    B, d = eliminate(mode*(n+1), equations)
    matrix = [[0]*d for _ in range(d)]

    def add(i, j, weight):
        if not weight:
            return
        for a, x in B[i]:
            for b, y in B[j]:
                matrix[a][b] += x*y*weight
                matrix[b][a] += x*y*weight

    bound = (645 if zero else 690)*SCALE//1000
    add(pole(0), pole(0), bound)
    add(pole(1), pole(1), bound)
    add(pole(0), pole(1), -2*SCALE)
    for a in range(mode):
        for b in range(mode):
            for j in range(n):
                w = next(nums)
                add(ix(a,j), ix(b,j), w)
                add(pole(a), ix(b,j), -w)
            for i, j in E:
                add(ix(a,i), ix(b,j), next(nums))
    w = next(nums)
    add(pole(0), pole(0), w)
    add(pole(1), pole(1), -w)
    assert next(nums, None) is None
    positive_definite(matrix)


if __name__ == '__main__':
    rows = iter((Path(__file__).parent / 'five.txt').read_text().splitlines())
    counts = [0]*3
    for label, args in cases():
        key, mode, *weights = next(rows).split()
        assert key == label
        verify(*args, int(mode), map(int, weights))
        counts[0 if args[3] else int(mode)-1] += 1
    assert next(rows, None) is None
    print('forced, regular, extended', counts)
