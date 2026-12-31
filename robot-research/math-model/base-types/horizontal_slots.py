"""Generate miss patterns with a distinguished horizontal slot, 056bp18."""
from collections import Counter
from itertools import combinations, permutations, product
import sys

NINE = range(9)
rows = {
    2: (1, 1, 2, 2, 0, 0, 0, 0, 0),
    3: (1, 1, 2, 2, 4, 4, 0, 0, 0),
    4: (1, 1, 2, 6, 12, 8, 0, 0, 0),
}


def minimal(miss, sym):
    for p in sym:
        if tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in miss)) < miss:
            return False
    return True


def one_repeat(case):
    # Both cases have all four misses among the seven singleton bases.
    # Row 2 contains the unique target of the repeat. In case 1 rows 3
    # and 4 have an additional prescribed contact.
    stop = 5 if case else 3
    sym = [tuple(range(stop)) + p for p in permutations(range(stop, 9))]
    edges = [p for p in combinations(range(2, 9), 2) if not (case and p == (3, 4))]
    for miss in combinations(edges, 4):
        if any(sum(x in p for p in miss) > 2 for x in range(2, 9)):
            continue
        if minimal(miss, sym):
            yield case, 4, 3 if case else 2, miss


def symmetries(case):
    if case == 4:
        return [a + b + c for a, b, c in product(
            permutations((0, 1)), [(2, 3, 4, 5), (5, 4, 3, 2)], permutations((6, 7, 8)))]
    out = []
    for blocks in permutations(range(1, case)):
        order = (0,) + blocks
        for flips in product((0, 1), repeat=case):
            start = tuple(2*order[i] + (j ^ flips[i]) for i in range(case) for j in (0, 1))
            for rest in permutations(range(2*case, 9)):
                out.append(start + rest)
    return out


def more_repeats(case):
    inc = rows[case]
    sym = symmetries(case)
    # Pairs sharing a ray or already witnessing a mate contact cannot be misses.
    edges = [(i, j) for i, j in combinations(NINE, 2)
             if not inc[i] & inc[j] and not any(inc[i] & f and f & inc[j] for f in inc)]
    cliques = [set(t) for size in (7, 8) for t in combinations(NINE, size)
               if all(not inc[i] & inc[j] for i, j in combinations(t, 2))]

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

    for j in {2: (2, 3), 3: (0, 1), 4: (0,)}[case]:
        possible = [miss for miss in combinations(edges, j) if valid(miss)]
        for w in range(2, 9):
            if min(p[w] for p in sym) != w:
                continue
            stable = [p for p in sym if p[w] == w]
            for miss in possible:
                if minimal(miss, stable):
                    yield case, j, w, miss


if __name__ == '__main__':
    counts = Counter()
    for case in range(5):
        cases = one_repeat(case) if case < 2 else more_repeats(case)
        for i, j, w, miss in cases:
            print(i, j, w, *(z for q in miss for z in q))
            counts[i, j] += 1
    print(counts, file=sys.stderr)
