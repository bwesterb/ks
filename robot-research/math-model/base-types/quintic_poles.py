"""Exact coefficient checks for the two placements in 056ao2."""
from fractions import Fraction
from itertools import product
from math import factorial


def coefficients(f, n):
    """Newton interpolation on 0, ..., n with ascending coefficients."""
    y = [f(i) for i in range(n + 1)]
    a = [Fraction(0)] * (n + 1)
    w = [1]
    for j in range(n + 1):
        for i, z in enumerate(w):
            a[i] += Fraction(z * y[0], factorial(j))
        y = [b - a for a, b in zip(y, y[1:])]
        w = [c - j*b for c, b in zip([0] + w, w + [0])]
    return tuple(a)


def resultant(a, b):
    """Sylvester determinant for ascending coefficients."""
    n = len(a) + len(b) - 2
    m = [list((0,)*i + s + (0,)*(n-len(s)-i))
         for s in (a, b) for i in range(n+1-len(s))]
    det = 1
    for i in range(n):
        if not m[i][i]:
            for j in range(i+1, n):
                if m[j][i]:
                    m[i], m[j] = m[j], m[i]
                    det = -det
                    break
            else:
                return 0
        det *= m[i][i]
        for j in range(i+1, n):
            h = Fraction(m[j][i], m[i][i])
            for k in range(i, n):
                m[j][k] -= h * m[i][k]
    return det


def P(v, t):
    b = 1 + v
    y = 1 + t - v
    return ((1+t)*b**4*y**4 + 4*v*b*b*y*y*(2*t*v*v - (b+t)**2)
            + 16*v**4*t*(b*b+t))


def Q(v, t):
    return ((1+v)**2 + (1-v)*t)**2 - 4*v*t*(1+t)


def value(a, x):
    return sum(c*x**i for i, c in enumerate(a))


R = (-79, -39, 62, 62, 9, 1)
S = (-23, -3, 10, 26, 5, 1)
for v in range(37):
    a = coefficients(lambda t: P(v, t), 5)
    b = coefficients(lambda t: Q(v, t), 2)
    assert resultant(a, b) == 4096*v**10*(v+1)**4*value(R, v)*value(S, v)

for f, squareclass, index, lower in [(R, 94, 2**10*823, 972542627),
                                      (S, 61, 2**10*67, 917470958)]:
    for degree in (1, 2):
        for coeff in product(range(3), repeat=degree):
            g = coeff + (1,)
            a = list(f)
            while len(a) > degree:
                c = a.pop()
                for i in range(degree):
                    a[i-degree] = (a[i-degree] - c*g[i]) % 3
            assert any(a)
    derivative = tuple(i*z for i, z in enumerate(f) if i)
    disc = resultant(f, derivative)
    assert disc == squareclass * index**2
    assert value(f, Fraction(lower, 10**9)**2) < 0
    assert value(f, Fraction(lower+2, 10**9)**2) > 0
    print(f, "discriminant", disc, "square class", squareclass)
