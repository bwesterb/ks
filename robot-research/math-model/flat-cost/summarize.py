"""Summarise the checked-in sample. No external files or solvers are needed."""
from collections import defaultdict
from csv import DictReader
from math import hypot, sqrt
from pathlib import Path
from statistics import mean, median, stdev
import sys


FLAT = {
    (28, 12): 103, (28, 13): 794,
    (29, 11): 7, (29, 12): 53, (29, 13): 426, (29, 14): 3480,
    (30, 11): 4, (30, 12): 28, (30, 13): 218, (30, 14): 1913,
}


def load():
    measured = defaultdict(list)
    loose_samples = defaultdict(list)
    extended = defaultdict(list)
    roots = defaultdict(dict)
    sequence = []
    with Path(__file__).with_name('tail.csv').open() as f:
        rows = [tuple(map(int, row.values())) for row in DictReader(f)]
    tail = {i: (cap, c, limited, us) for i, cap, c, limited, us in rows}
    assert len(tail) == len(rows)
    extended_time = 0
    elapsed = 0
    with Path(__file__).with_name('probe.csv').open() as f:
        for row in DictReader(f):
            n, t, i, d, w, cap, c, limited, us, loose, wedges = map(int, row.values())
            sequence.append((n, t, i, d, w, cap, loose, wedges))
            assert 0 <= c <= cap and (not limited or c == cap)
            assert (n, t) in FLAT and w >= 1 and us > 0
            elapsed += us
            if d:
                assert d in (4, 6) and cap == 4096
                measured[d, t, n].append((w, c, limited))
                loose_samples[d, t, n].append((w*c, loose >= 3))
                if d == 6:
                    if limited:
                        high, new_c, hit, usec = tail.pop(len(sequence))
                        assert high == 16384 and c <= new_c <= high
                        assert not hit or new_c == high
                        extended_time += usec
                    else:
                        new_c, hit = c, 0
                    extended[t, n].append((w, new_c, hit, loose >= 3))
            else:
                assert cap in (512, 8192) and cap not in roots[n, t, i]
                assert limited and c == cap
                roots[n, t, i][cap] = c, us
    assert not tail and len(roots) == 48 and len(sequence) == 2272
    assert len(measured) == 14
    if '--archive' in sys.argv:
        from probe import features, plan
        expected = [(n, t, i, d, w, cap, *features(line))
                    for n, t, i, d, w, line, _, caps in plan() for cap in caps]
        assert sequence == expected
    print(len(sequence), 'runs, solver CPU seconds', round(elapsed/10**6, 2))
    print(len(rows), 'extended runs, solver CPU seconds', round(extended_time/10**6, 2))
    return measured, roots, loose_samples, extended


def report(measured, roots, loose_samples, extended):
    print('rays bases depth draws censored clipped_conflicts_per_pattern_B SE_B max_share%')
    for (d, t, n), data in sorted(measured.items()):
        v = [w*c/10**9 for w, c, _ in data]
        print(n, t, d, len(data), sum(k for w, c, k in data),
              f'{mean(v):.5g}', f'{stdev(v)/sqrt(len(v)):.3g}', f'{100*max(v)/sum(v):.2f}')
    print('ratios to the previous order, weighted across all flat patterns')
    print('rays bases depth cap per_pattern total approx_relative_SE%')
    for (d, t, n), data in sorted(measured.items()):
        if (d, t, n-1) not in measured:
            continue
        for cap in (4096, 512):
            v = [w*min(c, cap) for w, c, _ in data]
            old = [w*min(c, cap) for w, c, _ in measured[d, t, n-1]]
            ratio = mean(v)/mean(old)
            rel = hypot(stdev(v)/mean(v)/sqrt(len(v)), stdev(old)/mean(old)/sqrt(len(old)))
            print(n, t, d, cap, f'{ratio:.3f}', f'{ratio*FLAT[n,t]/FLAT[n-1,t]:.3f}',
                  f'{100*rel:.1f}')
    print('root CPU microseconds per additional conflict')
    print('rays bases pairs median aggregate')
    rates = defaultdict(list)
    for (n, t, i), pair in roots.items():
        a, b = pair[512]
        c, d = pair[8192]
        assert c >= a
        if c > a:
            rates[n, t].append((d-b, c-a))
    for (n, t), data in sorted(rates.items()):
        med = median(us/c for us, c in data)
        total = sum(us for us, c in data)/sum(c for us, c in data)
        print(n, t, len(data), f'{med:.2f}', f'{total:.2f}')
    print('rays bases depth draws_with_3+_loose weighted_share% approx_SE_points')
    for (d, t, n), data in sorted(loose_samples.items()):
        share = sum(w*event for w, event in data)/sum(w for w, _ in data)
        err = stdev(w*(event-share) for w, event in data)/sqrt(len(data))/mean(w for w, _ in data)
        print(n, t, d, sum(e for w, e in data), f'{100*share:.1f}', f'{100*err:.1f}')
    print('depth 6, 16384 conflicts')
    print('rays bases draws censored censored_share% clipped_B SE_B loose% SE_points per_pattern total relative_SE%')
    for (t, n), data in sorted(extended.items()):
        v = [w*c/10**9 for w, c, _, _ in data]
        cut = sum(w*c for w, c, hit, _ in data if hit)/sum(w*c for w, c, _, _ in data)
        share = sum(w*c for w, c, _, e in data if e)/sum(w*c for w, c, _, e in data)
        err = stdev(w*c*(e-share) for w, c, _, e in data)/sqrt(len(v))/mean(v)/10**9
        comparison = []
        if (t, n-1) in extended:
            old = [w*c/10**9 for w, c, _, _ in extended[t, n-1]]
            ratio = mean(v)/mean(old)
            rel = hypot(stdev(v)/mean(v)/sqrt(len(v)), stdev(old)/mean(old)/sqrt(len(old)))
            comparison = [f'{ratio:.3f}', f'{ratio*FLAT[n,t]/FLAT[n-1,t]:.3f}', f'{100*rel:.1f}']
        print(n, t, len(v), sum(k for w, c, k, e in data), f'{100*cut:.1f}', f'{mean(v):.5g}',
              f'{stdev(v)/sqrt(len(v)):.3g}', f'{100*share:.1f}', f'{100*err:.1f}', *comparison)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    report(*load())
