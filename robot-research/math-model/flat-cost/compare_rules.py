"""Summarise the paired trials of 032c or 032d without a solver or archive."""
from collections import defaultdict
from pathlib import Path
import sys


def analyse(files):
    counts = defaultdict(dict)
    for path in files:
        for record in Path(path).read_text().splitlines():
            idx, depth, i, w, mask, c, limited, micros = map(int, record.split())
            assert depth == 5 and 0 <= i < 256 and w > 0
            assert limited in (0, 1) and 0 <= c <= 65536
            if limited:
                assert c == 65536
            group = counts[idx, mask]
            assert i not in group
            group[i] = w, c, limited, micros
    assert {i for i, mask in counts} == {328, 336}
    print('list mask conflicts capped seconds higher lower weighted-ratio')
    for idx, mask in sorted(counts):
        v = counts[idx, mask]
        old = counts[idx, 0]
        assert set(v) == set(old) == set(range(256))
        assert all(v[i][0] == old[i][0] for i in v)
        def weighted(rows):
            return sum(w*c for w, c, _, _ in rows.values())
        print(idx, mask, sum(x[1] for x in v.values()), sum(x[2] for x in v.values()),
              round(sum(x[3] for x in v.values())*1e-6, 3),
              sum(v[i][1] > old[i][1] for i in v),
              sum(v[i][1] < old[i][1] for i in v),
              round(weighted(v)/weighted(old), 5))
    methods = {m for idx, m in counts}
    assert methods in ({0, 1, 5, 13}, {0, 13, 25})
    assert len(counts) == 2*len(methods)
    if 25 in methods:
        for idx in (328,336):
            new = counts[idx,25]
            old = counts[idx,13]
            print(idx,'higher/lower from mask 13',
                  sum(new[i][1] > old[i][1] for i in new),
                  sum(new[i][1] < old[i][1] for i in new))
            for m in (0,13):
                assert all(new[i][2] <= counts[idx,m][i][2] for i in new)


if __name__ == '__main__':
    analyse(sys.argv[1:] or [Path(__file__).with_name('paired.txt')])
