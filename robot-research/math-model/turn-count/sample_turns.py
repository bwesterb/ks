"""Generate directed angle tables for check_turns.cpp. See 040b."""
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
    for r, s in [(1000, 1000), (1037, 1000), (1055, 1000),
                 (1000, 1037), (1000, 1055)]:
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
        print(up(15675*a), up(1200*(210*a+35*a*a)/64), up(1200*(7+35*a)/8),
              max(0, (10000-60000*square(i)).lo//S))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
