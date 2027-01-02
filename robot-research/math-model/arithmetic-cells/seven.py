"""Print the checked seven-adic cell data for seven.cpp."""
from itertools import combinations, permutations, product
from cells import G, primitive, dot, mask
from larger import overlaps


def check():
    M = [(3, 6, -2), (6, -2, 3), (-2, 3, 6)]
    assert all(dot(x, y) == 49 * (i == j)
               for i, x in enumerate(M) for j, y in enumerate(M))

    def apply(x):
        return primitive(tuple(dot(x, v) for v in M))

    H = {x for x in G if apply(x) in G}
    V = sorted(H) + sorted(G - H)
    assert len(H) == 7
    Q = [V.index(apply(x)) for x in V[:7]]
    assert Q == [5, 2, 1, 3, 4, 0, 6]
    arms = {}
    for p in permutations(range(3)):
        for d in product((1, -1), repeat=3):
            arm = [V.index(primitive(tuple(x[p[i]] * d[i] for i in range(3))))
                   for x in V[:7]]
            arms.setdefault(frozenset(V[j] for j in arm), arm)
    assert len(arms) == 8 and set(arms) == set(overlaps(7))
    assert all(len(a & b) == 1 for a, b in combinations(arms, 2))
    assert all(sum(x in a for a in arms) <= 2 for x in G)
    assert list(arms.values())[0] == list(range(7))
    print(*Q)
    for x in V:
        print(mask(j for j, y in enumerate(V) if not dot(x, y)))
    for arm in arms.values():
        print(*arm)


if __name__ == "__main__":
    check()
