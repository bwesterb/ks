"""Summarise the paired trials of 032c without a solver or archive."""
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
    assert {m for idx, m in counts} == {0, 1, 5, 13}
    assert len(counts) == 8


if __name__ == '__main__':
    analyse(sys.argv[1:] or [Path(__file__).with_name('paired.txt')])
