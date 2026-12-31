"""Disjoint-row check and input for mate_density.cpp, see 056bp17."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys


def disjoint(pattern):
    """Count unused slots and admissible sets including the unique unused one."""
    assert len(pattern) == 81
    rows = [set(range(i, i + 3)) for i in range(0, 27, 3)]
    neighbours = [rows[x // 3] - {x} for x in range(27)]
    for i, j in combinations(range(9), 2):
        a, b = pattern[9*i + j], pattern[9*j + i]
        if a == '.':
            assert b == '.'
            continue
        p, q = 3*i + int(a), 3*j + int(b)
        neighbours[p].add(q)
        neighbours[q].add(p)
    assert sum(map(len, neighbours)) == 2*(27 + 30)
    empty = [x for x in range(27) if len(neighbours[x]) == 2]
    single = [x for x in range(27) if len(neighbours[x]) == 3]

    def colour(todo, unavailable):
        if not todo:
            return True
        i = min(todo, key=lambda j: len(rows[j] - unavailable))
        return any(colour(todo - {i}, unavailable | neighbours[x])
                   for x in rows[i] - unavailable)

    count = 0
    if len(empty) == 1:
        for d in (3, 4):
            for anchors in combinations(single, d):
                all_anchors = empty + list(anchors)
                if any(a in neighbours[b] or neighbours[a] & neighbours[b]
                       for a, b in combinations(all_anchors, 2)):
                    continue
                count += 1
                assert colour(set(range(9)), set(all_anchors))
    return len(empty), count


# Rows 0 and 1 share x, and row 2 meets both of them via x.
# Row 3 is W. All other row pairs are candidates for a miss.
pairs = [(i, j) for j in range(3, 9) for i in range(j)]
index = {p: k for k, p in enumerate(pairs)}
perms = [a + (2, 3) + b for a in permutations(range(2))
         for b in permutations(range(4, 9))]
images = [tuple(index[tuple(sorted((p[i], p[j])))] for i, j in pairs)
          for p in perms]


def dense_enough(miss):
    for x in range(2):
        if sum(x not in p for p in miss) < 4:
            return False
        for y in range(2, 9):
            count = sum(x not in p and y not in p for p in miss)
            if count == 0:
                return False
            if count == 1:
                if not any(x in p and y not in p for p in miss):
                    return False
                if sum(y in p and x not in p for p in miss) < 2:
                    return False
    return True


def patterns():
    """Build miss sets one edge at a time, keeping one per symmetry class."""
    old = [()]
    for size in range(1, 6):
        layer = set()
        for row in old:
            for i in range(len(pairs)):
                if i in row:
                    continue
                t = row + (i,)
                if any(sum(x in pairs[j] for j in t) > (1 if x < 2 else 3)
                       for x in range(9)):
                    continue
                layer.add(min(tuple(sorted(p[k] for k in t)) for p in images))
        old = sorted(layer)
        if size >= 4:
            for row in old:
                miss = [pairs[k] for k in row]
                if dense_enough(miss):
                    yield miss


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    path = Path(__file__).resolve().parent / '../frame-cliques/nine_classes.txt'
    data = path.read_text().splitlines()
    assert len(data) == 9
    for i, line in enumerate(data):
        a, b = line.split()[:2]
        result = disjoint(a)
        assert disjoint(b) == result
        print(i, *result, file=sys.stderr)
    counts = Counter()
    for miss in patterns():
        counts[len(miss)] += 1
        print(len(miss), *(x for p in miss for x in p))
    print(counts, file=sys.stderr)


if __name__ == '__main__':
    main()
