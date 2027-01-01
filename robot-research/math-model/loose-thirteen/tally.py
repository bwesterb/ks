"""Classify the flat 29-ray incidence list and, optionally, the archived probes."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import gzip
import os
import sys

MODEL = Path(__file__).resolve().parents[1]
ROOT = Path(os.environ.get('KS_RESULTS', '~/ks-results')).expanduser()/'agents'


def details(line):
    tokens = line.strip().split()
    if tokens[0] == 'S':
        tokens = tokens[3:]
    b = [set(map(int, x.split(','))) for x in tokens]
    assert len(b) == 13
    assert Counter(Counter(x for row in b for x in row).values()) == {1: 19, 2: 10}
    adj = [{j for j, y in enumerate(b) if i != j and x & y} for i, x in enumerate(b)]
    d = list(map(len, adj))
    assert sum(d) == 20
    keys = [tuple(sorted(d[j]-1 for j in v)) for v in adj if len(v) == 3]
    best = max(keys, key=lambda a: (sum(a), a), default=(0, 0, 0))
    key = ''.join(map(str, best))
    fork = any(a.count(2) >= 2 for a in keys)
    return key, d.count(0), fork, any(2 in a for a in keys)


def profile(line):
    return details(line)[:3]


def group(line):
    key, h, fork, meet = details(line)
    if h >= 3:
        return 'three loose'
    if fork:
        return 'two neighbours'
    if meet:
        return 'adjacent'
    return 'remaining ' + key


def count():
    p = MODEL/'flat-data'/'flat13.txt'
    table = Counter(profile(line) for line in p.read_text().splitlines())
    for key in sorted({k for k, _, _ in table}):
        print(key, *[sum(table[key, h, f] for f in (True, False)) for h in range(6)],
              'additional fork exclusions', sum(table[key, h, True] for h in range(3)))
    print('total', sum(table.values()), 'removed by 094',
          sum(n for (_, h, f), n in table.items() if h >= 3 or f))
    for k, n in sorted(Counter(map(group, p.read_text().splitlines())).items()):
        print(k, n)


def timings():
    # Keep the three samples and their distinct numbering schemes separate.
    a = ROOT/'ring5'/'SEARCH'/'a'
    with gzip.open(ROOT/'cover31'/'P8'/'e_29_13.gz', 'rt') as f:
        rows = f.readlines()
    assert len(rows) == 9388
    stats = defaultdict(Counter)
    for line in (a/'s1.1.txt').read_text().splitlines():
        t, flat, i, _, seconds, status, _ = line.split()
        if (t, flat) != ('13', '1'):
            continue
        row = (a/'st'/f'13.{i}').read_text()
        assert row == rows[int(i)]
        g = stats[group(row)]
        g['initial'] += 1
        g['timeout'] += int(status == '124')
    for f in sorted([*a.glob('s1.1.probe.*.txt'), *a.glob('s1.1.random.*.txt')]):
        for line in f.read_text().splitlines():
            t, flat, i, _, seconds, p, *_ = line.split()
            if (t, flat) != ('13', '1'):
                continue
            g = stats[group(rows[int(i)])]
            g['probes'] += 1
            g['estimated hours'] += max(0, float(seconds)-0.07)/float(p)/3600
    clipped = (ROOT/'cover31'/'A1'/'lists'/'s29.13').read_text().splitlines()
    with (MODEL/'flat-cost'/'probe.csv').open() as f:
        for rec in csv.DictReader(f):
            if (rec['n'], rec['t']) != ('29', '13'):
                continue
            g = stats[group(clipped[int(rec['line'])-1])]
            g['clipped'] += 1
            g['cap'] += int(rec['censored'])
    for k, c in sorted(stats.items()):
        print(k, {name: round(v, 3) for name, v in c.items()})


if __name__ == '__main__':
    count()
    if '--timing' in sys.argv:
        timings()
