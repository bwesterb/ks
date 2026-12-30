"""Generate directed angle tables for check_promoted.cpp. See 043b."""
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check import table, SCALE
from enclosures import S, cos, pi

N = 1024
UNIT = 10**9
assert SCALE % UNIT == 0
DIV = SCALE//UNIT


def up(x):
    return -(-x.hi//S)


def main():
    print(N)
    for r, s in [(1000, 1000), (1080, 1000), (1000, 1080)]:
        row = table(N, r, s)
        print(*[-(-h//DIV) for l, h in row])
        if r == s:
            ordinary = [l//DIV for l, h in row]
    print(*[max(ordinary[i], ordinary[i-N]) for i in range(2*N)])

    promoted = [l//DIV for l, h in table(N, 1000, 970)]
    print(*[max(promoted[i], ordinary[i-N]) for i in range(2*N)])
    reduced = [l//DIV for l, h in table(N, 970, 1000)]
    print(*[max(reduced[i], reduced[i-N]) for i in range(2*N)])

    squares = [cos(pi*i/N)**2 for i in range(N//2+1)]

    def square(i):
        j = i % N
        return squares[min(j, N-j)]

    for i in range(N):
        a = square(2*i)
        j = i % (N//2)
        b = square(min(j, N//2-j)).hi
        t = isqrt(2*13824**2*max(0, S-b)//b)
        g = isqrt(27648**2 * square(i).hi // S)+1
        print(max(0, 13824-t), up(2304*(-77+210*a+35*a*a)/64),
              up(2304*(7+35*a)/8), max(0, 13824-g))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
