"""Directed constant checks for 033b. See 011 and 013 for the integral."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi


def G(i,j):
    return 2*f(pi*i/(2*j))


def U(k):
    return ((4+k)*G(4,4+k) - 4*G(1,1))/2


def check():
    A = 155524
    B = 26240
    C = 562926
    # Increments for dividing a quarter into 2 and then 3 arcs.
    private_1 = (2*G(1,2)-G(1,1))/2
    private_3 = (3*G(1,3)-2*G(1,2))/2
    for value, bound in ((private_1,A),(private_3,B),(U(3),C),(U(4),4*A)):
        assert value.hi*10**7 < bound*S
    slack = 66*A - 10**7
    assert 64*A == 9953536 < 10**7
    assert slack == 264584
    assert 2*A > 2*A-B > slack
    assert A + 2*(4*A-C) == 273864 > slack
    print('All four constants and both budget comparisons verified.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
