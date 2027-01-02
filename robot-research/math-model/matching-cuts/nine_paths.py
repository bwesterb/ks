"""090g. Enumerate nine lists in paths and cycles, or verify a solver log."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys


def parts():
    for n in range(1, 10):
        for cycle in range(1+(n >= 5)):
            deg = [2]*n
            if not cycle:
                deg[0] -= 1
                deg[-1] -= 1
            for tags in product(*(range(max(d, 1), 4) for d in deg)):
                if sum(3-t for t in tags) > 5 or tags > tags[::-1]:
                    continue
                if cycle and any(tags > q[k:]+q[:k] for q in (tags, tags[::-1])
                                 for k in range(n)):
                    continue
                yield n, cycle, tags


def diagrams():
    pieces = list(parts())

    def visit(start, room, marks, bags):
        if not room:
            if not marks:
                yield bags
            return
        for i in range(start, len(pieces)):
            n, cycle, tags = pieces[i]
            if n > room:
                break
            cost = 3*n-sum(tags)
            if cost <= marks:
                yield from visit(i, room-n, marks-cost, bags+[(n, cycle, tags)])

    yield from visit(0, 9, 5, [])


def row(bags):
    # Relabel in order of list size for the solver.
    sizes = [t for n, cycle, tags in bags for t in tags]
    label = sorted(range(9), key=lambda i: sizes[i])
    pos = [label.index(i) for i in range(9)]
    result = []
    offset = 0
    for n, cycle, tags in bags:
        for i in range(n-1+cycle):
            a, b = offset+i, offset+(i+1) % n
            result.append((1 << pos[a]) | (1 << pos[b]))
            sizes[a] -= 1
            sizes[b] -= 1
        offset += n
    assert min(sizes) >= 0
    result += [1 << pos[j] for j in range(9) for _ in range(sizes[j])]
    s = ''.join(str(sum(int(b >> i & 1) for b in result)) for i in range(9))
    assert sum(map(int, s)) == 22
    return s, sorted(result)


def instances():
    for bags in diagrams():
        sizes, masks = row(bags)
        if len(masks) <= 18:
            yield sizes, len(masks), masks


if __name__ == '__main__':
    data = sorted(instances())
    counts = Counter(n for s, n, v in data)
    assert [counts[i] for i in range(13, 19)] == [10, 221, 688, 899, 667, 348]
    if len(sys.argv) == 1:
        for s, n, v in data:
            print(s, n, *v)
    else:
        tally = Counter()
        for (s, n, _), line in zip(data, Path(sys.argv[1]).read_text().splitlines(),
                                   strict=True):
            tag, size, state, signs, intervals, rows = line.split()
            assert (tag, int(size), state) == (s, n, '20')
            for j, count in enumerate([1, rows, signs, intervals]):
                tally[n, j] += int(count)
        for n in sorted(counts):
            print(n, *(tally[n, j] for j in range(4)))
