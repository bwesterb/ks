"""057zzar. Incidence choices before pairing ordinary slots at six centres."""
from collections import Counter
from itertools import combinations, permutations
import sys


def relabel(edges, p):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in edges))


def systems(n, e):
    """Graphs on n vertices with e edges up to permutation, with stabilizer."""
    vertices = range(n)
    perms = list(permutations(vertices))
    seen = set()
    for edges in combinations(combinations(vertices, 2), e):
        if edges in seen:
            continue
        stabilizer = []
        for p in perms:
            image = relabel(edges, p)
            seen.add(image)
            if image == edges:
                stabilizer.append(p)
        yield edges, stabilizer


def assignments(K, L):
    required = [1+sum(i in t for t in K) for i in range(6)]
    room = [3-sum(i in t for t in L) for i in range(4)]
    options = {k: [t for t in combinations(range(4), k)
                   if not any(i in t and j in t for i, j in L)]
               for k in set(required)}
    rows = [None]*6

    def solve(i):
        if i == 6:
            assert not any(room)
            yield tuple(rows)
            return
        for s in options[required[i]]:
            if any(room[j] == 0 for j in s):
                continue
            rows[i] = s
            for j in s:
                room[j] -= 1
            if max(room) <= 5-i:
                yield from solve(i+1)
            for j in s:
                room[j] += 1

    yield from solve(0)


def shapes():
    for t in range(4):
        for K, A in systems(6, 3-t):
            for L, B in systems(4, t):
                seen = set()
                for S in assignments(K, L):
                    if S in seen:
                        continue
                    for b in B:
                        X = tuple(tuple(sorted(b[i] for i in row)) for row in S)
                        for a in A:
                            seen.add(tuple(X[i] for i in a))
                    yield K, L, S


def arcs(K, L, S):
    W = [x for x in combinations(range(6), 2) if x not in K]
    W += [(x, 6+i) for x in range(6) for i in S[x]]
    W += [(6+i, 6+j) for i, j in L]
    assert len(W) == 24
    return W


if __name__ == '__main__':
    counts = Counter()
    for i, (K, L, S) in enumerate(shapes()):
        W = arcs(K, L, S)
        counts[len(L)] += 1
        print(i, *(x for t in W for x in t))
    print(sum(counts.values()), counts, file=sys.stderr)
