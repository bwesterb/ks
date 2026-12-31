"""Count basis structures before and after the geometric multiplicity tests.

External data for incidence counts from cover31. Optional timing records
from ring5. They need no numbering agreement between the two archives.
"""
import argparse
from collections import Counter
import csv
from functools import cache
from pathlib import Path
import os
import runpy

ROOT = Path(os.environ.get("KS_RESULTS", "~/ks-results")).expanduser()/"agents"
LISTS = ROOT/"cover31/A1/lists"
TIMES = ROOT/"ring5/SEARCH/a"


@cache
def flat_lookup():
    folder = Path(__file__).resolve().parents[1]/'flat-data'
    read = runpy.run_path(str(folder/'check.py'))['read']
    keys = {read(line,12,29):i for i,line in
            enumerate((folder/'flat12.txt').read_text().splitlines(),1)}
    assert len(keys)==53
    return read,keys


def flat_number(line):
    read,keys = flat_lookup()
    return keys[read(' '.join(line.split()[3:]),12,29)]


def classify(line, original=False):
    tag, order, count, *words = line.split()
    n, t = int(order), int(count)
    assert tag == 'S' and t == len(words)
    bases = [tuple(map(int, w.split(','))) for w in words]
    r = [0]*n
    for a, b, c in bases:
        r[a] += 1
        r[b] += 1
        r[c] += 1
    assert min(r) > 0
    d, e = sorted(r, reverse=True)[:2]
    # Pass one. 056x, 057zl.
    # The latest count includes 056ay also at n = 30.
    exceptional = (n, t) == (30, 12) and original != "latest"
    if t < 12 or d > (3 if exceptional else t-10):
        return d, 0
    # Pass two. 057zk, 057zj, 057zh. k is a lower bound,
    # including one extra neighbour at every private ray.
    if d+e > t-7:
        return d, 1
    k = [int(x == 1) for x in r]
    for a, b, c in bases:
        s = r[a]+r[b]+r[c]
        if s > t-6:
            return d, 1
        k[a] += s-r[a]-2
        k[b] += s-r[b]-2
        k[c] += s-r[c]-2
    if any(v+w > t-6 for v, w in zip(r, k)):
        return d, 1
    if t == 12:
        if d == 3:
            # 056ad and 056be. (3,2,2) already fails pass two.
            if k[r.index(3)] not in (1, 2):
                return d, 2
        else:
            # 056av. Some ordinary ray nonorthogonal to all
            # three ordinary axes must survive even here.
            for base in bases:
                if all(r[x] == 2 for x in base):
                    touched = set(base)
                    for b in bases:
                        if not set(base).isdisjoint(b):
                            touched.update(b)
                    needed = 1 if n == 30 or original is True else (3 if original == 'latest' else 2)
                    if sum(v == 2 and x not in touched for x, v in enumerate(r)) < needed:
                        return d, 2
            if n==29 and original=='latest' and flat_number(line) in (21,22):
                return d, 2
    return d, 3


def inventory(original):
    print('order bases all single combined final flat flat-left')
    lost = set()
    for t in (11, 12, 13, 14):
        for n in (29, 30):
            c = Counter()
            with (LISTS/f's{n}.{t}').open() as f:
                for i, line in enumerate(f, 1):
                    d, stage = classify(line, original)
                    c[stage] += 1
                    if d == 2:
                        c['flat'] += 1
                        if stage == 3:
                            c['left'] += 1
                        else:
                            lost.add((n, t, i))
            print(n, t, i, i-c[0], c[2]+c[3], c[3], c['flat'], c['left'], flush=True)
    print('flat losses at 12 and up by one-based line', sorted(x for x in lost if x[1] >= 12))
    samples = Counter()
    with Path(__file__).with_name('probe.csv').open() as f:
        for row in csv.DictReader(f):
            n, t, i = (int(row[k]) for k in ('n', 't', 'line'))
            if n in (29, 30) and 12 <= t <= 14:
                samples[n, t, int(row['censored']), int((n, t, i) in lost)] += 1
    print('clipped probes by (n,T,censored,excluded)', sorted(samples.items()))


def timings(original):
    print('s1 initial sample. T flat sampled excluded censored censored-excluded'
          ' logged-seconds excluded-seconds')
    stats = {}
    for line in (TIMES/'s1.1.txt').read_text().splitlines():
        t, flat, i, size, seconds, status, candidates = line.split()
        d, stage = classify((TIMES/'st'/f'{t}.{i}').read_text(), original)
        assert (d == 2) == bool(int(flat))
        gone = stage < 3
        assert status in ('0', '124')
        v = stats.setdefault((t, flat), [0]*6)
        for j, a in enumerate((1, gone, status == '124', gone and status == '124',
                               float(seconds), float(seconds)*gone)):
            v[j] += a
    for k, v in sorted(stats.items()):
        print(*k, *[round(a, 2) for a in v])
    estimates = []
    for name in ('wide', 'probe', 'random'):
        stat = Counter()
        for f in TIMES.glob(f's1.1.{name}.*.txt'):
            for line in f.read_text().splitlines():
                t, flat, i, *_ = line.split()
                d, stage = classify((TIMES/'st'/f'{t}.{i}').read_text(), original)
                assert (d == 2) == bool(int(flat))
                stat[int(t), int(flat), int(stage < 3)] += 1
                if t == '12' and flat == '1':
                    # The same two probe estimators as ring5/SEARCH/a/wide.py
                    x = line.split()
                    value = float(x[4]) if name == 'wide' else (
                        max(0, float(x[4])-.07)/float(x[5])/3600)
                    estimates.append((value, stage < 3, i, name))
        print(name, 'by (T, flat, excluded)', sorted(stat.items()))
    for pool in (estimates, [v for v in estimates if v[3] == 'wide']):
        print('12 flat, top three', sorted(pool, reverse=True)[:3])
        for data in (pool, sorted(pool)[:-1]):
            print(len(data), 'sum', round(sum(v for v, *_ in data), 2),
                  'excluded', round(sum(v for v, gone, *_ in data if gone), 2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timings', action='store_true')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--original', action='store_true',
                       help='Use the first version of 056av with one surviving edge')
    group.add_argument('--latest', action='store_const', const='latest', dest='original',
                       help='Three edges at order 29, 066f on patterns 21 and 22, and 056ay')
    args = parser.parse_args()
    if args.timings:
        timings(args.original)
    inventory(args.original)
