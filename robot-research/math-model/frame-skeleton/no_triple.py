"""095e. Fifteen interiors with no interior triple and eight or nine sides."""
from collections import Counter
import lzma
from pathlib import Path
import sys
import tempfile

import side_order
from eleven_sides import read_graph
from recover14 import fixed_by_index, TYPES

# Each component of order at least three, by degree sequence.
# Graph6 string, records after logarithms, records after intervals.
TESTS = {
    ('112',): ('NoC?G?@???_??@????G', 1898, 1227),
    ('11123',): ('NsO?G?@???_??@????G', 5, 4),
    ('1113', '112'): ('Ns?GO?@???_??@????G', 15, 11),
    ('11222',): ('NqG?G?@???_??@????G', 27, 10),
    ('112', '1122'): ('Nq?GO?@???_??@????G', 158, 61),
    ('112', '112', '112'): ('NoCO?CA???_??@????G', 177, 66),
}
DATA = side_order.OLD/'no_triple.xz'


def kind(graph):
    adj = read_graph(graph)
    ans = []
    left = set(range(15))
    while left:
        u = [left.pop()]
        for x in u:
            children = left & set(adj[x])
            left -= children
            u.extend(children)
        a = sorted(len(adj[x]) for x in u)
        assert 1 <= a[0] <= a[-1] <= 3 and sum(a) == 2*(len(u)-1)
        if len(u) > 2:
            ans.append(''.join(map(str, a)))
    return tuple(sorted(ans))


def verify(replay):
    for k, (g, n, m) in TESTS.items():
        assert kind(g) == k
    with lzma.open(DATA, 'rt', encoding='ascii') as f:
        rows = f.read().splitlines()
    assert Counter(row.split()[0] for row in rows) == {g: m for g, n, m in TESTS.values()}
    if replay:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            side_order.compile_all(work)
            actual = []
            for g, n, m in TESTS.values():
                raw = work/'input.g6'
                raw.write_text(g+'\n')
                _, count, accepted = side_order.stream(work, raw)
                print(g, count, len(accepted), flush=True)
                assert count == n and len(accepted) == m
                actual.extend(accepted)
            assert Counter(rows) == Counter(actual)
    print('checking', len(rows), 'rows', flush=True)
    stats = Counter()
    copies, = [v for k, v in TYPES[:3] if k == 'peres33']
    for row in rows:
        g = row.split()[0]
        sides = 8 if kind(g) == ('112',) else 9
        fixed = fixed_by_index(row, distinct=False)
        rays = set(fixed.values())
        assert len(rays) == len(fixed)
        assert any(p <= rays for p in copies)
        stats[sides, len(fixed)] += 1
    print(stats)
    assert stats == {(8,12):923, (8,13):255, (8,14):48, (8,15):1, (9,12):152}


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--replay']):
        raise SystemExit('usage: python3 -B no_triple.py [--replay]')
    verify(len(sys.argv) > 1)
