"""107x. Nine available lists with exactly five duplicated rays and a full list."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys


def shapes():
    # The first argument is the number of edges in the third arm.
    # The ordinary paths are separate components, in decreasing order.
    # Codes 11 and 12 below have their own edge lists and symmetry tests.
    for arm, paths in [(1, (2, 2)), (1, (3,)), (2, (2,)), (3, ())]:
        edges = [(0, 1), (0, 2), (0, 3)]
        edges += [(i, i+1) for i in range(3, arm+2)]
        start = arm+3
        for n in paths:
            edges += [(i, i+1) for i in range(start, start+n-1)]
            start += n
        yield arm, paths+(1,)*(9-start), edges
    yield 11, (1, 1, 1), [(0, 1), (0, 2), (0, 3), (3, 4), (1, 5)]
    yield 12, (1, 1, 1), [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)]


def canonical(arm, paths, tags):
    if arm == 11:
        if (tags[1], tags[5]) > (tags[3], tags[4]):
            return False
    elif arm == 12:
        if tags[1] > tags[2] or tags[4] > tags[5] or tags[1:3] > tags[4:6]:
            return False
    elif tags[1] > tags[2] or (arm == 1 and tags[2] > tags[3]):
        return False
    prev = ()
    off = 9-sum(paths)
    for n in paths:
        p = tags[off:off+n]
        off += n
        if p > p[::-1] or (len(prev) == n and prev > p):
            return False
        prev = p
    return True


def jobs():
    for arm, paths, edges in shapes():
        deg = Counter(v for pair in edges for v in pair)
        for tags in product(*(range(max(deg[i], 1), 4) for i in range(9))):
            if sum(tags) != 22 or not canonical(arm, paths, tags):
                continue
            order = sorted(range(9), key=tags.__getitem__)
            pos = [order.index(i) for i in range(9)]
            masks = [(1 << pos[x]) | (1 << pos[y]) for x, y in edges]
            masks += [1 << pos[i] for i in range(9) for _ in range(tags[i]-deg[i])]
            sizes = ''.join(str(tags[i]) for i in order)
            assert len(masks) == 17
            yield arm, paths, sizes, len(masks), sorted(masks)


def main():
    data = sorted(jobs(), key=lambda z: (z[3], z[0], z[2], z[4]))
    assert len(data) == 432
    if len(sys.argv) == 1:
        for _, _, s, n, masks in data:
            print(s, n, *masks)
        return
    tally = Counter()
    lines = Path(sys.argv[1]).read_text().splitlines()
    for (arm, paths, s, n, _), line in zip(data, lines, strict=True):
        tag, size, state, signs, intervals, rows = line.split()
        assert (tag, int(size), state) == (s, n, '20')
        for j, count in enumerate([1, rows, signs, intervals]):
            tally[arm, paths, j] += int(count)
    for arm, paths, _ in shapes():
        print(arm, paths, *(tally[arm, paths, j] for j in range(4)))


if __name__ == '__main__':
    main()
