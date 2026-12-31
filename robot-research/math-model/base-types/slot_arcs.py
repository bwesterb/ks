"""Exact residuals for the nonmonotone widths used in 056al."""
from pathlib import Path
import sys

ARC = Path(__file__).resolve().parent.parent/'zero-arcs'
sys.path.insert(0, str(ARC))
from check import check, check_pi, certificate


def drop(widths):
    return max(a-b for i, a in enumerate(widths) for b in widths[i:])


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    file = ARC/'arcs5.txt'
    L, B, C, P = check(file)
    n, rows, _ = certificate(file)
    error = 0
    for e, p, w in rows:
        assert 2*e < n
        u = w[e:n-e+1]
        omega = drop(u)
        j = n*max(0, max(a-b for a, b in zip(u, u[1:])))
        assert 4*omega <= p and 10000*j*omega <= 58**2*p*p
        gamma = drop([a-b for a, b in zip(u, reversed(u))])
        error += gamma
    assert error == 215623562
    print('double correction', error)
    for f, m in [(1, 14), (2, 31)]:
        excess = 4*L + (14-f)*B - (16-f)*P - 2*m*C
        if f == 2:
            excess -= error
        print('repairs', f, 'contacts', m, 'double residual', excess)
        assert excess > 0


if __name__ == '__main__':
    main()
