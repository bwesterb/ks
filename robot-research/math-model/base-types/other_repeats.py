"""056bp19 and 056bp20. Generate diagrams with an isolated repeat x."""
from itertools import combinations, permutations
from collections import Counter
import sys

NINE = range(9)
rows = {
    # Columns are rays. Column zero is the twofold x.
    2: (1, 1, 2, 2, 0, 0, 0, 0, 0),
    3: (1, 1, 2, 2, 4, 4, 0, 0, 0),
    4: (1, 1, 2, 6, 12, 8, 0, 0, 0),
    5: (1, 1, 2, 6, 4, 0, 0, 0, 0),
    6: (1, 1, 2, 2, 2, 0, 0, 0, 0),
    7: (1, 1, 2, 2, 4, 12, 8, 0, 0),
    8: (1, 1, 2, 2, 4, 4, 8, 8, 0),
}


def symmetry(inc):
    # Preserve the intersection graph of rows fixing the pair X.
    nonempty = sum(bool(t) for t in inc)
    for p in permutations(range(2, nonempty)):
        order = (0, 1) + p
        if any(bool(inc[i] & inc[j]) != bool(inc[order[i]] & inc[order[j]])
               for i, j in combinations(range(2, nonempty), 2)):
            continue
        for a in ((0, 1), (1, 0)):
            for b in permutations(range(nonempty, 9)):
                yield a + p + b


def generate(inc):
    sym = list(symmetry(inc))
    edges = [(i, j) for i, j in combinations(NINE, 2)
             if not inc[i] & inc[j] and not any(inc[i] & f and f & inc[j] for f in inc)]
    cliques = [set(t) for size in (7, 8) for t in combinations(NINE, size)
               if all(not inc[i] & inc[j] for i, j in combinations(t, 2))]
    intersections = sum(bool(x & y) for x, y in combinations(inc, 2))
    reserve = 0
    for bit in (2, 4, 8):
        if sum(bool(f & bit and f != bit) for f in inc) <= 1:
            reserve += max(0, sum(bool(f & bit) for f in inc) - 1)

    def valid(miss):
        for old in cliques:
            minimum = 1 if len(old) == 7 else 3
            k = sum(i in old and j in old for i, j in miss)
            if k < minimum:
                return False
            if k == minimum:
                for x in set(NINE) - old:
                    contacts = sum(not inc[x] & inc[y] for y in old)
                    if contacts - sum(x in p and any(z in old for z in p) for p in miss) > 5:
                        return False
        return True

    for j in range(8 - intersections - reserve):
        seen = set()
        for miss in combinations(edges, j):
            if miss in seen or not valid(miss):
                continue
            for p in sym:
                image = tuple(sorted(tuple(sorted((p[i], p[k]))) for i, k in miss))
                seen.add(image)
            yield j, miss


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["partners"])
    partners = bool(sys.argv[1:])
    counts = Counter()
    for i, inc in rows.items():
        for j, miss in generate(inc):
            if partners and (i > 4 or j > {2: 3, 3: 1, 4: 0}[i]):
                continue
            code = i + 10 * partners
            print(code, j, *inc, *(z for q in miss for z in q))
            counts[code, j] += 1
    print(counts, file=sys.stderr)
