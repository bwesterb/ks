"""Exact covering for the last inequalities in 064zy2. Standard Python 3."""

from collections import Counter
from itertools import product
from math import comb, prod


class Poly(dict):
    """Integer polynomial in d,v,y,t/4. Keys are tuples of exponents."""

    @staticmethod
    def lift(x):
        return Poly({(0, 0, 0, 0): x}) if isinstance(x, int) else x

    def __add__(self, other):
        result = Poly(self)
        for i, x in self.lift(other).items():
            result[i] = result.get(i, 0) + x
        return result

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return (-1) * self + other

    def __mul__(self, other):
        result = Poly()
        for i, x in self.items():
            for j, y in self.lift(other).items():
                k = tuple(a + b for a, b in zip(i, j))
                result[k] = result.get(k, 0) + x * y
        return result

    __rmul__ = __mul__


def inequalities():
    d, v, y, t4 = (
        Poly({tuple(int(i == j) for j in range(4)): 1})
        for i in range(4)
    )
    t = 4*t4
    m = d*v
    K, X, k, N = 1-d, 1-y, 1-m*y, 1-d*y
    p, Y, L = 1-m*y*t, 1-m*y*X*t, 1-m*y*k*t
    # Each of the first four must be nonpositive.
    B = y*(1-m)*(K*p + (1-2*d*y+d*y*y)*t) - N*(1-m*y*N*t)
    C = t*X*k*N*p - Y*(N-K*k*p)
    H = m*(p+d*K*y*y*t) - d*p
    F = 4*d*X*t*L*(d*X*L+m*y*K) - K*K*p
    # Both of the last two positive imply success of AD.
    A = L*Y - y*t*(K*m*y+d*X*L)
    D = ((Y-t*X*k*p-y*N*t)*(K+d*t*X*X*L)
         + Y*(1-d*y*X*t)*k*k*t*K*p)
    return B, C, H, F, A, D


def transform(poly):
    """In every variable substitute a/(1+a) and clear its denominator."""
    poly = {i: x for i, x in poly.items() if x}
    degrees = tuple(map(max, zip(*poly)))
    for j, n in enumerate(degrees):
        result = Counter()
        for i, x in poly.items():
            k = n - i[j]
            for a in range(k + 1):
                key = (*i[:j], i[j] + a, *i[j+1:])
                result[key] += x * comb(k, a)
        poly = result
    shape = tuple(n + 1 for n in degrees)
    return shape, [poly[i] for i in product(*(range(w) for w in shape))]


def split(data, j):
    """Replace a by 33b/(65+32b), or by (32+65b)/33."""
    shape, coeffs = data
    n = shape[j] - 1
    stride = prod(shape[j+1:])
    left, right = [0]*len(coeffs), [0]*len(coeffs)
    for start in range(0, len(coeffs), (n+1)*stride):
        for k in range(n + 1):
            pos = start + k*stride
            row = coeffs[pos:pos+stride]
            if not any(row):
                continue
            # 33^k b^k (65+32b)^(n-k)
            for i in range(n-k+1):
                factor = comb(n-k, i) * 33**k * 65**(n-k-i) * 32**i
                a = pos + i*stride
                for s, value in enumerate(row):
                    left[a+s] += factor * value
            # 33^(n-k) (32+65b)^k
            for i in range(k+1):
                factor = comb(k, i) * 33**(n-k) * 65**i * 32**(k-i)
                a = start + i*stride
                for s, value in enumerate(row):
                    right[a+s] += factor * value
    return (shape, left), (shape, right)


def positive(data):
    _, coeffs = data
    return min(coeffs) >= 0 and max(coeffs) > 0


def verify(tables, stats, depth=0):
    for name, table in zip(("B", "C", "H", "F"), tables):
        if positive(table):
            stats[name] += 1
            return depth
    if positive(tables[4]) and positive(tables[5]):
        stats["AD"] += 1
        return depth
    if depth >= 30:
        raise ArithmeticError("unresolved box")
    j = (3, 2, 0, 1)[depth % 4]
    left, right = zip(*(split(table, j) for table in tables))
    return max(verify(left, stats, depth + 1),
               verify(right, stats, depth + 1))


if __name__ == "__main__":
    counts = Counter()
    deepest = verify(tuple(map(transform, inequalities())), counts)
    print(sum(counts.values()), "boxes, maximum depth", deepest)
    print(dict(sorted(counts.items())))
