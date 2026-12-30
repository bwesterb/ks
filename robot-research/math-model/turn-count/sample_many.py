"""Generate directed angle tables for check_many.cpp. See 040d."""
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check import table, SCALE
from enclosures import S, cos, pi

N = 4096
UNIT = 10**9
assert SCALE % UNIT == 0
DIV = SCALE//UNIT


def up(x):
    return -(-x.hi//S)


def main():
    print(N)
    for r, s in [(1000, 1000), (1050, 1000), (1000, 1050), (39, 40)]:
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
              up(3000*(7+35*a)/8), max(0, 18000-g),
              max(0, a.lo*10**6//S), min(10**6, up(a*10**6)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
