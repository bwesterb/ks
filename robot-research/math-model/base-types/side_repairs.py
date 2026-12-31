"""Check the monotone widths and contact thresholds for 056ae."""
from itertools import accumulate
from pathlib import Path
import sys

ARC = Path(__file__).resolve().parent.parent/'zero-arcs'
sys.path.insert(0, str(ARC))
from check import check, check_pi, certificate


class MonotoneTable:
    name = 'arcs3-monotone'

    def read_text(self):
        N, rows, Q = certificate(ARC/'arcs3.txt')
        lines = [f'{N} {len(rows)}']
        changes = []
        for e, p, w in rows:
            assert 2*e < N
            v = list(accumulate(w, max))
            changes.extend((e, i) for i in range(N+1) if w[i] != v[i])
            lines.append(' '.join(map(str, [e, p, *v[e:]])))
        assert changes == [(0, 46), (0, 48)]
        for i in range(N//2+1):
            lines.append(' '.join(str(Q[i, j]) for j in range(i, N-i+1)))
        return '\n'.join(lines)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    L, B, C, P = check(MonotoneTable())
    for b in range(1, 10):
        caps = []
        for f in range(1, min(3, max(2, b))+1):
            num = 2*(9-b)*L + (2*b-f)*B - (16-f)*P
            caps.append(-(-num//(2*C)))
        maximum = 36 - b*(b-1)//2 + b*b//3
        if b >= 3:
            assert caps[2] > min(maximum, 36)
        print(b, *caps, 'maximum', min(maximum, 36))


if __name__ == '__main__':
    main()
