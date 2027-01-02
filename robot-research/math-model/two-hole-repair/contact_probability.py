"""Bounds for a common tentative label on the contacts of a frame, 107zzg."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from weighted_labels import M, SCALE, layers, loss

UNIT = 10**12
DEN = 120 * 9 * UNIT


def atan(d, m):
    return sum(F((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(m))


def table():
    # Machin's identity, alternating bounds for pi.
    left = 16*atan(5, 14) - 4*atan(239, 5)
    right = 16*atan(5, 15) - 4*atan(239, 4)
    assert 3 < left < right < 4

    def partial(x, n):
        return sum((-1)**i * x**(2*i) / factorial(2*i) for i in range(n))

    lo, hi = [], []
    for i in range(91):
        lo.append((UNIT*partial(right*i/180, 12)) // 1)
        hi.append(-((-UNIT*partial(left*i/180, 13)) // 1))
        assert lo[i] <= hi[i] <= lo[i]+2
    lo[90] = hi[90] = 0
    return (lo + [-h for h in hi[89::-1]],
            hi + [-l for l in lo[89::-1]])


lo, hi = table()


def small(q, z):
    """Is z / UNIT^3 strictly below the lower bound on c(q)?"""
    return z <= 0 or z*z*(UNIT**2+lo[q]**2) < UNIT**6 * lo[q]**2


@lru_cache(None)
def width(t, a, q):
    if not small(q, hi[a]*UNIT**2):
        return 180
    part = (lo[t+1] if a > 90 else hi[t])*hi[a]*UNIT
    for j in range(91):
        if small(q, part + hi[89-t]*hi[abs(90-a)]*hi[j]):
            return j
    return 90


def gap(a, b):
    # cos gamma <= 1 - 2 cot(a+1) cot(b+1).
    y = hi[89-a]*hi[89-b]
    x = y - 2*lo[a+1]*lo[b+1]
    return max(i for i in range(181) if y*lo[i] >= x*UNIT)


def common(a, b=None):
    if b is not None:
        g = gap(a, b)
    total = 0
    for q in range(5, 46, 5):
        assert small(q, hi[55]*UNIT**2)
        for t in range(55):
            if small(q, hi[t]*UNIT**2):
                break
            u = width(t, a, q)
            assert u <= 90
            s = 2*u
            if b is not None:
                v = width(t, b, q)
                if v <= 90:
                    s = min(s, max(0, u+v-g))
            total += s*(hi[t] - lo[t+1])
    return total


def check():
    p, q = common(76), common(104)
    r = max((common(a,b),a,b)
            for a in range(60,76) for b in range((179-a)//2,a+1))
    print("Denominator", DEN, "pair", p, q, "triple", r)
    assert 25*max(p+q, r[0]+3*q) < 4*DEN
    for T in range(12, 17):
        seq = []
        for e in range(6):
            w = 3*(T-e)
            for n in range(1, min(w, 30-3*e)+1):
                m = M[n] + layers(w-n, n)
                charge = loss(w, m, max(0,2*n-w)) + 8*e*SCALE//25
                seq.append((charge,e,n))
        print(T, max(seq))
        assert max(seq)[0] < (4 if T <= 13 else 5)*SCALE


if __name__ == "__main__":
    assert __debug__
    check()
