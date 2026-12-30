"""The transition-matrix inequality with the fourth harmonic in 040c."""
from fractions import Fraction as F
from math import isqrt

P = 1 << 16
P2 = P*P
P4 = P2*P2
ZERO, UNIT, TARGET = 0, P, F(8, 9)


def fee(n, d):
    # Floor at scale P of a lower bound using an upper square root.
    assert 0 <= n <= d
    return max(0,P-1-isqrt(2*(d-n)*P2//(d+n)))


def verify(sign):
    # The first entry is active, with absolute value a and normalised
    # row and column imbalances d,e. Transpose if necessary so d <= e.
    stack = [(0, 0, 0, P)]
    count, min_size = 0, P
    while stack:
        a, d, e, h = stack.pop()
        if d > e+h:
            continue
        loss = 2*a+fee(d, P)+fee(e, P)
        if loss >= UNIT:
            continue
        count += 1
        min_size = min(min_size, h)
        A, D, E = a+h, d+h, e+h
        p, q = a*a, A*A
        x, X, y, Y = d*d, D*D, e*e, E*E
        root = isqrt((P2-x)*(P2-y))+1
        # Upper bound on the sum of fourth powers, in units of 1/(4P^8).
        cross = (A*(P2+q)*D*E*root if sign > 0 else
                 -a*(P2+p)*d*e*isqrt((P2-X)*(P2-Y)))
        total = (4*q*q*P4 + 2*(P2-p)**2*(2*P2+X+Y)*P2
                 + (P4+q*q)*(P2+X)*(P2+Y)
                 + 6*q*(P2-x)*(P2-y)*P2 + 4*cross*P)
        J = (35*F(total, 4*P4*P4)-63)/8

        def cell(x, X, y, Y, s):
            # One entry in the opposite block. x..X and y..Y now
            # include the signs for the chosen row and column.
            l = isqrt((P-X)*(P-Y))*P
            u = (isqrt((P-x)*(P-y))+1)*P
            v = a*isqrt((P+x)*(P+y))
            w = A*(isqrt((P+X)*(P+Y))+1)
            den = 4*P4
            if s > 0:
                r, R = (l+v)**2, (u+w)**2
            else:
                r = max(0, l-w, v-u)**2
                R = max(0, u-v, w-l)**2
            if 4*r >= den:
                return ZERO

            def imbalance(x, X):
                # If r/den <= t <= R/den is the squared entry and j is
                # another square on the same row, use |1-t-2j|/(1-t).
                low = 2*P*(P2-q)*(P+x)
                high = 2*P*(P2-p)*(P+X)
                return fee(max(0, den-R-2*high, 2*low-den+r), den-r)

            return max(ZERO, UNIT-isqrt(r)//P
                       - imbalance(x, X)-imbalance(y, Y))

        # Other active entries must be on one diagonal of this block.
        first = cell(d, D, e, E, sign) + cell(-D, -d, -E, -e, sign)
        other = cell(-D, -d, e, E, -sign) + cell(d, D, -E, -e, -sign)
        if F(UNIT-loss+max(first, other), P)+J/6 <= TARGET:
            continue
        assert h >= 2, (sign, a, d, e)
        h //= 2
        for i in (a, a+h):
            for j in (d, d+h):
                for k in (e, e+h):
                    stack.append((i, j, k, h))
    print('sign', sign, 'active boxes', count, 'smallest side', F(min_size, P))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify(1)
    verify(-1)
