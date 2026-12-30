"""Directed angular checks for 046. One free blocker and one or two fixed mates."""
from pathlib import Path
import runpy

helpers = runpy.run_path(str(Path(__file__).resolve().parents[1] / "flat-winners" / "check.py"))
table, SCALE = helpers['table'], helpers['SCALE']
UNIT = 10**7


def verify(n, case):
    assert n % 4 == 0
    data = table(n, 1000, 1000)
    up = [b for a, b in data]*2
    lo = [a for a, b in data]*2
    best = 0
    for a in range(n//4+1):
        # Azimuth k*pi/(2n). First fixed mate at 0, second, if present,
        # at a*pi/n for case 1 or a*pi/n + pi/2 for case 2.
        fixed = [max(up[k], up[k-2*a-(case-1)*n] if case else 0)
                 for k in range(2*n)]
        wins = [min(max(lo[k], lo[k-n]), max(lo[k-2*a], lo[k-2*a-n]))
                for k in range(2*n)]
        base = sum(max(0, i-j) for i, j in zip(fixed, wins))
        floor = [max(i, j) for i, j in zip(fixed, wins)]
        # Free blocker at -j*pi/n, swept around the whole circle.
        for j in range(n):
            more = sum(max(0, x-z) for x, z in zip(up[2*j:], floor))
            best = max(best, base+more)
    upper = -(-UNIT*best//(2*n*SCALE))
    correction = -(-25000000//(n*n))
    print("centre", n, case, upper, "+", correction, "=", upper+correction)
    assert upper+correction <= (535000 if case else 382500)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for case in range(3):
        verify(320, case)
