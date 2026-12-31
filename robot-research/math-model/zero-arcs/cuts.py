"""One angular table and the scalar inequalities of 027h."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

import check

assert __debug__


def six():
    check.check_pi()
    path = check.HERE / 'six-arcs.txt'
    L, B, C, P = check.check(path)
    N, rows, Q = check.certificate(path)
    assert N == 32
    U = [sum(w[i] for e, p, w in rows) for i in range(N+1)]
    A = min(U[i]+U[k-i]-Q[i,k-i] for k in range(30,33) for i in range(k+1))
    surplus = 6*min(A,L) - 5*P - 15*C
    assert surplus > 0
    assert F(1,15) < F(37,400)  # One forced ray, then use 027e.
    print('tilted pair score', A, 'surplus', surplus)


def budgets():
    # Upper bounds on squared overlaps at budgets 0 through 8.
    b = [0, 0, F(1,9), F(1,5), F(558,1000)**2, F(69,100)**2,
         F(7,8)**2, F(31,33)**2, F(1599,1600)**2]
    for size, low, total in [(2,1,9), (3,2,10)]:
        maximum, witness = max((sum(b[i] for i in parts), parts)
                               for parts in combinations_with_replacement(
                                   range(low,9), size) if sum(parts) <= total)
        assert maximum < 1
        print('budget', total, 'worst split', witness, 'maximum', maximum)


if __name__ == '__main__':
    six()
    budgets()
