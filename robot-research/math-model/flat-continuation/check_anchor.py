"""Directed angular bounds for a centre with one shared mate, as in 031b."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check import table, report


def anchor(n, denominator, allowances):
    assert n % 4 == 0
    h = table(n, 1000, 1000)
    # First mate pair at 0 and pi/2. Its shared mate is at 0.
    pair = [max(h[i][0], h[i-n][0]) for i in range(2*n)]
    extra = [x[1] for x in table(n, 1000, denominator)]
    single = double = 0

    for d in range(n//4+1):
        # The second pair starts at d * pi/n.
        lower = [min(pair[i], pair[i-2*d]) for i in range(2*n)]
        threshold = [max(t, mate[1]) for t, mate in zip(lower, h)]
        shared = sum(threshold) - sum(lower)
        prefix = []
        for i in range(n):
            # Two periods of the gain beyond the shared mate alone.
            p = [0]
            for k, t in enumerate(threshold):
                p.append(p[-1] + max(0, extra[k-2*i]-t))
            prefix.append(p + [s+p[-1] for s in p[1:]])
        single = max(single, shared + max(p[2*n] for p in prefix))
        for i in range(n):
            x = prefix[i]
            for j in range(i+1, n):
                y = prefix[j]
                mid = i+j
                gain = (x[mid]-x[2*i] + y[2*j]-y[mid] +
                        y[mid+n]-y[2*j] + x[2*n+2*i]-x[mid+n])
                double = max(double, shared + gain)

    report('mate and one extra', n, single, 1, allowances[0])
    report('mate and two extras', n, double, 1, allowances[1])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    anchor(320, 1000, (382500, 546500))
    anchor(320, 1037, (337500, 462180))
