"""098a. Locate expensive cases in the old split probes, without extrapolating."""
from collections import defaultdict
import gzip
from pathlib import Path
from count13 import classify, loose, parse

root = Path.home() / 'ks-results' / 'agents'
directory = root / 'ring5' / 'SEARCH' / 'a'
with gzip.open(root / 'cover31' / 'P8' / 'e_29_13.gz', 'rt') as f:
    rows = f.readlines()
assert len(rows) == 9388

parts = defaultdict(list)
for filename in sorted([*directory.glob('s1.1.probe.*.txt'),
                        *directory.glob('s1.1.random.*.txt')]):
    for line in filename.read_text().splitlines():
        t, flat, index, rc, time, prob, *_ = line.split()
        if t != '13':
            continue
        i = int(index)
        b = parse(rows[i])
        if (directory / 'st' / f'13.{i}').exists():
            assert (directory / 'st' / f'13.{i}').read_text() == rows[i]
        n, h, tag = classify(b)
        assert n == 29 and int(flat) == (h == 0)
        if tag != 'survive':
            group = 'removed'
        elif h:
            group = f'nonflat, {h} high'
        else:
            group = 'flat, >=3 loose' if loose(b) >= 3 else 'flat, <=2 loose'
        # Match final.py in the archive, including its 0.07 second allowance.
        parts[group].append((i, max(0, float(time)-0.07)/float(prob)/3600))
for group, probe in sorted(parts.items()):
    print(group, len({i for i, t in probe}), len(probe), round(sum(t for i, t in probe), 4))
