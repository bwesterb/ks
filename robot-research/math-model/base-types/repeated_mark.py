"""Exact rational brackets for the two optima in 056bt3."""
from fractions import Fraction as Q


def root(poly, a, b):
    a, b = Q(a, 10000), Q(b, 10000)
    assert poly(a) < 0 < poly(b)
    for _ in range(32):
        m = (a + b) / 2
        if poly(m) <= 0:
            a = m
        else:
            b = m
    return a, b


def check_examples():
    # r = -u s. Entries between F and S after removing positive factors.
    # The double root uses t = 4q(1+q) and u = 1/(2(1+q)).
    # Throughout q > 1/2 we have u < 1/2, u(1+q) < q,
    # q(1 + u^2 t) > u. This gives sign matrix -++ / +-+ / ++-.
    q, t, u = Q(1, 3), Q(2), Q(1, 2)
    assert (1 + q)*u*u*t - u*t + q == 0
    matrix = [
        [-u, 1 + u*t, 1 + q*t*(1-u)],
        [1 + u*t, u*(1 + q) - q, 1 + u*t],
        [q*(1 + u*u*t) - u, 1 + u*t,
         -q*(1 + u*u*t) - u*u*t*(1 + q*t) - q*u*t],
    ]
    assert [[(v > 0) - (v < 0) for v in row] for row in matrix] == [
        [-1, 1, 1], [1, 1, 1], [0, 1, -1]
    ]


def F_bounds(a, b):
    return 4*a*(1+a) + 1/(4*b**3) + 2/b + 1


def H_bounds(a, b):
    return 4*a*(1+a) + 1/(4*b*b) + 2 + 1/b


def U(q, h):
    return ((1+q)*h-1)/(h*(h+q-1))


def main():
    a, b = root(lambda q: 32*q**5 + 16*q**4 - 8*q**2 - 3, 6446, 6447)
    assert Q(328327, 10**6)**2 < 1/F_bounds(b, a)
    assert 1/F_bounds(a, b) < Q(328328, 10**6)**2
    print('0.328327 < maximum absolute inner product < 0.328328')
    a, b = root(lambda q: (256*q**9 + 768*q**8 + 960*q**7 + 320*q**6
                           - 64*q**5 - 144*q**4 - 100*q**3
                           - 44*q**2 - 15*q - 2), 6338, 6339)
    assert Q(900104, 10**6)**2 < 1-U(b, H_bounds(a, b))
    assert 1-U(a, H_bounds(b, a)) < Q(900105, 10**6)**2
    print('0.900104 < minimum absolute determinant < 0.900105')
    check_examples()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
