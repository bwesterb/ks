"""Possible missing row contacts for 056bp16. The first is (3,4)."""
from itertools import permutations, combinations

pairs = [p for p in combinations(range(2, 9), 2) if p != (3, 4)]
symmetries = [(0, 1, 2) + a + b for a in permutations((3, 4))
              for b in permutations(range(5, 9))]
for miss in combinations(pairs, 3):
    all_miss = ((3, 4),) + miss
    if max(sum(i in p for p in all_miss) for i in range(2, 9)) > 2:
        continue
    for p in symmetries:
        if tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in miss)) < miss:
            break
    else:
        print(*(z for q in miss for z in q))
