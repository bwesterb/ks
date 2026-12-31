"""Generate the eight-row patterns for wing_density.cpp, see 056bp15."""
from collections import Counter
from itertools import combinations, permutations, product
import sys


def representatives(shared):
    # The first two pairs intersect. In the shared case pair (1,2)
    # already has its required contact, the repeated-repeated mate edge.
    fixed = [(0, 1), (0, 2), (1, 2)] if shared else [(0, 1), (2, 3)]
    choices = [p for p in combinations(range(8), 2) if p not in fixed]
    perms = []
    if shared:
        for p, q in product(permutations((1, 2)), permutations(range(3, 8))):
            perms.append((0,) + p + q)
    else:
        for swap, pos in product([0, 2], product([0, 1], repeat=2)):
            for p in permutations(range(4, 8)):
                perms.append(tuple(i ^ swap ^ pos[i // 2] for i in range(4)) + p)

    # 0 = neither axis, 1 and 2 = anchored at r or s.
    for axes in product(range(3), repeat=8):
        if shared and axes[0] and axes[0] == axes[1] == axes[2]:
            continue
        count = [axes.count(i) for i in [1, 2]]
        c = sum(count) - sum(axes[j] and axes[j] == axes[k] for j, k in fixed[:2])
        if c < 5 + shared or max(count) > 5:
            continue
        stabilizer = []
        for p in perms:
            alt = tuple(axes[i] for i in p)
            inv = tuple(3 - x if x else 0 for x in alt)
            if min(alt, inv) < axes:
                break
            if axes in [alt, inv]:
                stabilizer.append(p)
        else:
            # One representative row per distinct anchor on each axis.
            groups = []
            for a in [1, 2]:
                keep = [i for i in range(8) if axes[i] == a and not any(
                        i == k and axes[j] == a for j, k in fixed[:2])]
                groups.append((len(keep) - 3, set(combinations(keep, 2))))
            for need in range(5 + shared, min(6, c) + 1):
                for miss in combinations(choices, c - need):
                    if any(len(g.intersection(miss)) < lower for lower, g in groups):
                        continue
                    if any(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in miss)) < miss
                           for p in stabilizer):
                        continue
                    yield shared, need, c, axes, miss


if __name__ == '__main__':
    counts = Counter()
    for flag in [0, 1]:
        for kind, need, c, axes, miss in representatives(flag):
            counts[kind, need, c] += 1
            print(kind, need, c, *axes, len(miss), *(z for q in miss for z in q))
    print(counts, file=sys.stderr)
