"""056bp20. Check a pair of deficient perpendicular labels in nine disjoint bases."""
from itertools import combinations
from pathlib import Path


def check(pattern):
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

    tests = []
    if not empty:
        for k in (4, 5):
            for anchors in combinations(single, k):
                if any(neighbours[a] & neighbours[b] for a, b in combinations(anchors, 2)):
                    continue
                if sum(a in neighbours[b] for a, b in combinations(anchors, 2)) != 1:
                    continue
                mark = set(anchors)
                if colour(set(range(9)), mark):
                    tests.append((k, -1))
                    continue
                contacts = [(a, b) for a, b in combinations(set(range(27)) - mark, 2)
                            if b in neighbours[a] and a // 3 != b // 3]
                assert len(contacts) == 31 - k
                witnesses = sum(colour(set(range(9)) - {a // 3, b // 3},
                                       mark | neighbours[a] | neighbours[b])
                                for a, b in contacts)
                tests.append((k, witnesses))
                assert witnesses < len(contacts)
    return len(empty), sorted(tests)


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "frame-cliques" / "nine_classes.txt"
    lines = path.read_text().splitlines()
    assert len(lines) == 9
    for i, line in enumerate(lines):
        a, b = map(check, line.split()[:2])
        assert a == b
        print(i, *a)
