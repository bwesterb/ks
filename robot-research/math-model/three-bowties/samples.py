"""Generate the private-ray tables in 042c. Adapted from 040c."""
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check import table, SCALE
from enclosures import S, cos, f, pi

N = 4096
UNIT = 10**9
assert SCALE % UNIT == 0
DIV = SCALE//UNIT


def up(x):
    return -(-x.hi//S)


def main():
    # Cost of deleting one ordinary blocker at m=5.
    assert up(10**7*(2*f(pi/8)-f(pi/4))) <= 17621
    print(N)
    for r, s in [(1000, 1000), (1050, 1000), (975, 1000), (1000, 975)]:
        row = table(N, r, s)
        print(*[-(-h//DIV) for l, h in row])
        if r == s:
            ordinary = [l//DIV for l, h in row]
    print(*[max(ordinary[i], ordinary[i-N]) for i in range(2*N)])

    squares = [cos(pi*i/N)**2 for i in range(N//2+1)]

    def square(i):
        j = i % N
        return squares[min(j, N-j)]

    for i in range(N):
        a = square(2*i)
        j = i % (N//2)
        b = square(min(j, N//2-j)).hi
        t = isqrt(2*18000**2*max(0, S-b)//b)
        g = isqrt(36000**2 * square(i).hi // S)+1
        print(max(0, 18000-t), up(3000*(-77+210*a+35*a*a)/64),
              max(0, 18000-g))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
