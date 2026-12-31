"""One seven-frame determinant in Peres 33. See 067c."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'one-generator'))
from examples import ZERO, dot, mul, normal, read


TABLE = [
    [18, -6, -6, -3, -3,  6,  3],
    [-6, 18,  2,  1,  1, -2, -1],
    [-6,  2, 18,  9, -7, -2,  5],
    [-3,  1,  9, 18, -2,  5, -2],
    [-3,  1, -7, -2, 18, -7,-14],
    [ 6, -2, -2,  5, -7, 18,  9],
    [ 3, -1,  5, -2,-14,  9, 18],
]


def cosine(x, y):
    p = dot(x, y)
    a, b = mul(dot(x, x), dot(y, y))
    d = a*a-2*b*b
    return mul(mul(p, p), (Q(a, d), Q(-b, d)))


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    a, b = ZERO
    for i, t in enumerate(rows[0]):
        minor = [r[:i]+r[i+1:] for r in rows[1:]]
        u, v = mul(t, det(minor))
        a += (-1)**i*u
        b += (-1)**i*v
    return a, b


def check():
    rays, g = read('peres33.txt')
    indices = [(0, 5, 24), (0, 9, 28), (1, 6, 24), (1, 16),
               (2, 18), (5, 11, 25), (11, 18)]
    frames = []
    for row in indices:
        f = [rays[i] for i in row]
        if len(f) == 2:
            i, j = row
            assert not (g[i] & g[j])
            f.append(normal(*f))
        assert all(dot(x, y) == ZERO for x, y in combinations(f, 2))
        frames.append(f)
    gram = [[det([[cosine(x, y) for y in h] for x in f])
             for h in frames] for f in frames]
    assert gram == [[(Q(t, 18), Q(0)) for t in r] for r in TABLE]
    value, radical = det(gram)
    assert not radical and value == Q(1000, 19683) == 30*Q(10, 243)**2
    print('det K =', value)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
