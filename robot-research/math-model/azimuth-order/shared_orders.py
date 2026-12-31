"""Generate residue orders with one or two groups of paired horizontals."""
from itertools import combinations, combinations_with_replacement


def partitions(groups):
    # The numbers 0..14 are occurrences. Their quadrants are i modulo four.
    group = [k for k, size in enumerate(groups) for _ in range(size)]
    assert len(group) == 15
    twins = {i for i in range(4, 15) if group[i] == group[i-4]}

    def split(left, triples):
        if not left:
            yield groups, triples
            return
        i = left[0]
        if i in twins:
            earlier = next(t for t in triples if i-4 in t)
        for j, k in combinations(left[1:], 2):
            if (j-i) % 4 != 1 or (k-j) % 4 != 1:
                continue
            if not group[i] < group[j] < group[k]:
                continue
            if any(x in twins and x-4 in left for x in (j, k)):
                continue
            if i in twins and earlier[0] == i-4 and j < earlier[1]:
                continue
            rest = [t for t in left if t not in (i, j, k)]
            yield from split(rest, triples+[(i, j, k)])

    yield from split(list(range(15)), [])


def orders(q):
    for sizes in reversed(list(combinations_with_replacement(range(2, 6), q))):
        n = 15-sum(sizes)
        if q == 1:
            yield from partitions(list(sizes)+[1]*n)
        else:
            for p in range(n+1):
                yield from partitions([sizes[0]]+[1]*p+[sizes[1]]+[1]*(n-p))


if __name__ == '__main__':
    for q in (2, 1):
        records = list(orders(q))
        assert len(records) == (224 if q == 1 else 2227)
        for groups, triples in records:
            print(q, len(groups), *groups, *sum(triples, ()))
