"""Small integer checks of the composition bounds in 027i."""
from itertools import product
from math import isqrt

assert __debug__
S = 10**12


def join(u, v, upper):
    """u,v are squared overlaps in units S²."""
    assert u >= 0 and v >= 0
    if u+v >= S*S:
        return S
    a = isqrt(u*(S*S-v)) + upper
    b = isqrt(v*(S*S-u)) + upper
    return min(S, (a+b + (S-1)*upper)//S)


def binary(counts, upper):
    leaves = [S//3 + upper, isqrt(S*S//5) + upper,
              (557875+upper)*(S//10**6)]
    z = 0
    for p, k in zip(leaves, counts):
        for _ in range(k):
            z = join(z*z, p*p, upper)
    return z


def short_leaves():
    bounds = [(0,0), (0,0)]
    for m in range(2, 13):
        cases = [t for t in product(range(5), repeat=3)
                 if 3*t[0]+4*t[1]+5*t[2] <= m+1]
        winner = max(cases, key=lambda t: binary(t, False))
        low, high = (binary(winner, up) for up in (False, True))
        assert high < S
        assert all(low > binary(t, True) for t in cases if t != winner)
        bounds.append((low,high))
        print('binary', m, winner, low, high)
    for i in range(2, 10):
        for j in range(2, 12-i):
            assert bounds[i][1]**2+bounds[j][1]**2 < bounds[i+j][0]**2
    assert 2*binary((1,1,0), False)**2 > S*S


def with_five():
    limit = [0, 0, S//3+1, isqrt(S*S//5)+1, 557876*(S//10**6),
             69*(S//100)]
    for m in range(6, 13):
        value = max(join(limit[i]**2+limit[j]**2, limit[m-1-i-j]**2, True)
                    for i in range(m) for j in range(m-i))
        assert limit[-1] <= value < S
        limit.append(value)
        print('five allowed', m, value)


if __name__ == '__main__':
    short_leaves()
    with_five()
