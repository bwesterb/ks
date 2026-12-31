"""Identify the slot patterns and check their possible equalities in 056ao3."""
from functools import lru_cache
from itertools import combinations, permutations, product
import sys

from three_full_examples import I, bases, contacts, dot, grid


# Full contexts start at 0, 3, 6. The long options start at 9,
# short options at 15, horizontals at 21. The pole is 27.
ctx = {i: k for k, b in enumerate(bases) for i in b}
ordinary = frozenset((i, j) for i, j in contacts if j < 21)
merged = (ordinary - {(5, 12)}) | {(1, 5), (5, 7)}


def aliases(pattern):
    links = {(ctx[i], ctx[j]) for i, j in pattern}
    links |= {(v, u) for u, v in links}
    edges = set(pattern)
    for frame in bases:
        edges.update(combinations(frame, 2))
    edges.update((i, 27) for i in range(21, 27))

    def possible(i, j):
        if j < i:
            i, j = j, i
        if j == 27 or (i < 21 <= j):
            return False
        if ctx[i] == ctx[j] or (ctx[i], ctx[j]) in links:
            return False
        return not (9 <= i < j < 21)

    pairs = list(combinations(range(28), 2))
    permitted = [(i, j) for i, j in pairs if possible(i, j)]

    def join(g, i, j):
        a, b = sorted([g[i], g[j]])
        return tuple(a if h == b else h for h in g)

    @lru_cache(None)
    def search(g):
        if any(g[i] == g[j] and not possible(i, j) for i, j in pairs):
            return set()
        graph = {i: set() for i in set(g)}
        for i, j in edges:
            graph[g[i]].add(g[j])
            graph[g[j]].add(g[i])
        for a, b in combinations(graph, 2):
            both = graph[a] & graph[b]
            if len(both) >= 2:
                c, d = sorted(both)[:2]
                # In a formal square at least one pair of
                # opposite labels represents the same ray.
                return search(join(g, a, b)) | search(join(g, c, d))
        out = {g}
        for i, j in permitted:
            if g[i] == i and g[j] == j:
                out.update(search(join(g, i, j)))
        return out

    return sorted(tuple((i, j) for i, j in enumerate(g) if i != j)
                  for g in search(tuple(range(28))))


def identify(row):
    # A positive test only needs to exhibit one permutation.
    assert len(row) == 21
    own = {tuple(sorted(e)) for b in bases for e in combinations(b, 2) if max(e) < 21}
    edges = {(i, j) for i, j in combinations(range(21), 2) if row[i] >> j & 1}
    assert row == [sum(1 << (i+j-x) for i, j in edges if x in (i, j)) for x in range(21)]
    assert own <= edges
    edges -= own
    raw = sorted(edges)
    for name, pattern in [("ordinary", ordinary), ("merged", merged)]:
        if len(pattern) != len(raw):
            continue
        for perm in permutations(range(9, 15)):
            p = list(range(9)) + list(perm) + [i+6 for i in perm]
            if not all(tuple(sorted([p[i], p[j]])) in pattern for i, j in raw if i >= 9):
                continue
            for full in permutations([0, 3, 6]):
                for blocks in product(*(permutations(range(i, i+3)) for i in full)):
                    p[:9] = sum(blocks, ())
                    if all(tuple(sorted([p[i], p[j]])) in pattern for i, j in raw):
                        return name, tuple(p)
    raise AssertionError(row)


def check():
    for pattern in [ordinary, merged]:
        for group in aliases(pattern):
            print("ordinary" if pattern == ordinary else "merged", group)
    for w, kind in [(I("0.972542627", "0.972542629"), 2),
                    (I("0.917470958", "0.917470960"), 2),
                    (I("1.249534189", "1.249534191"), 1),
                    (I("0.935060269", "0.935060271"), 0)]:
        L, _, _ = grid(w, kind)
        assert all((dot(u, u) - 2*u[2]*u[2]).lo > 0 for u in L)


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as rows:
            for line in rows:
                if len(line.split()) == 21:
                    print(*identify(list(map(int, line.split()))))
