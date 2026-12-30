"""Verify the angular and discrete constants of 034 by directed arithmetic."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi


A = 155524
UNITS = 10**7
MAX_EDGES = (0, 0, 1, 3, 4, 6, 7)


@cache
def G(i, j):
    return 2*f(pi*i/(2*j))


def F(k, q):
    return ((2*k+q)*G(2*k, 2*k+q)-2*k*G(1, 1))/2


def check():
    assert (G(1, 2)-G(1, 1)/2).hi*UNITS < A*S
    for k in range(2, 8):
        for q in range(2*k+1):
            assert 100*UNITS*F(k, q).hi < (100*q+103*(k-1))*A*S
    for d in range(3, 7):
        assert (MAX_EDGES[d]+2*(d//2))//3 <= d-2
        assert MAX_EDGES[d] <= d+(d-3)//2
    for n in range(27, 31):
        m = 2*n-3+(n-27)//2
        costs = []
        for t in range((n+2)//3, n-17):
            w = 3*t-n
            costs.append(200*(m-3*t+MAX_EDGES[w])+103*w)
        assert max(costs)*A < 100*UNITS
        print(n, m, max(costs)/100)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
