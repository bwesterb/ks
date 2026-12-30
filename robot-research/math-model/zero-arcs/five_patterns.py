"""Generate the five-context obstruction patterns in 027g."""
from functools import lru_cache
from itertools import combinations, permutations, product

assert __debug__


def vertices(H):
    return 1+max(max(e) for e in H)


def edges(H):
    return [tuple(sorted(pair)) for e in H for pair in combinations(e, 2)]


def canonical(H):
    incidences = [tuple(i for i, e in enumerate(H) if x in e)
                  for x in range(vertices(H))]
    return min(tuple(sorted(tuple(sorted(p[i] for i in row)) for row in incidences))
               for p in permutations(range(len(H))))


@lru_cache(None)
def contexts(k):
    if k == 1:
        return (((0,1),), ((0,1,2),))
    representatives = {}
    for H in contexts(k-1):
        n = vertices(H)
        for size in (2,3):
            for old in ([1,2,0] if k == 5 else [1,0]):
                for shared in combinations(range(n), old):
                    if old == 2:
                        reach = {shared[0]}
                        for _ in range(3):
                            reach.update(set().union(*(e for e in H if reach.intersection(e))))
                        if shared[1] in reach:
                            continue
                    G = H + (shared+tuple(range(n, n+size-old)),)
                    representatives.setdefault(canonical(G), G)
    return tuple(representatives.values())


def obstructions(H):
    g = [set() for _ in range(vertices(H))]
    for x, y in edges(H):
        g[x].add(y)
        g[y].add(x)
    mandatory = [set(row) for row in g]
    hits = set()
    for t in product(*H):
        A = set(t)
        if not any(g[i] & A for i in A):
            hits.add(tuple(combinations(sorted(A), 2)))

    def legal(x, y):
        if y in g[x]:
            return False
        if g[y] & mandatory[x] or g[x] & mandatory[y]:
            return False
        return not any(g[u] & g[y] for u in g[x])

    def search(blocked, left, used):
        if not left:
            if all(any(set(a) & used == {e} for a in hits) for e in used):
                yield tuple(sorted(used))
            return
        options = min(([e for e in a if e not in blocked and legal(*e)]
                       for a in left), key=len)
        forbidden = set(blocked)
        for e in options:
            x, y = e
            g[x].add(y)
            g[y].add(x)
            yield from search(forbidden, [a for a in left if e not in a], used | {e})
            g[x].remove(y)
            g[y].remove(x)
            forbidden.add(e)

    yield from search(set(), sorted(hits), set())


def automorphisms(H):
    n = vertices(H)
    g = [set() for _ in range(n)]
    for x, y in edges(H):
        g[x].add(y)
        g[y].add(x)

    def visit(t):
        k = len(t)
        if k == n:
            assert {tuple(sorted(t[i] for i in e)) for e in H} == set(H)
            yield t
            return
        for x in range(n):
            if (x not in t and len(g[x]) == len(g[k]) and
                    all((z in g[x]) == (i in g[k]) for i, z in enumerate(t))):
                yield from visit(t+(x,))

    yield from visit(())


def relabel(G, p):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in G))


def patterns():
    for H in contexts(5):
        cases = set(obstructions(H))
        if not cases:
            continue
        perms = list(automorphisms(H))
        while cases:
            extra = min(cases)
            for p in perms:
                cases.discard(relabel(extra, p))
            yield H, extra


def orientations(H, extra):
    pairs = [e for e in H if len(e) == 2]
    transforms = [tuple(pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs)
                  for p in automorphisms(H) if relabel(extra, p) == extra]
    for P in product((0,1), repeat=len(pairs)):
        if not P or P[0] != 0 or 1 not in P:
            continue
        if any(P[i] == P[j] and set(pairs[i]) & set(pairs[j])
               for i, j in combinations(range(len(P)), 2)):
            continue
        if any(tuple(P[i] ^ P[t[0]] for i in t) < P for t in transforms):
            continue
        yield P


if __name__ == '__main__':
    print('context counts', [len(contexts(i)) for i in range(1,6)])
    for i, (H, extra) in enumerate(patterns()):
        print(i, H, extra, len(list(orientations(H, extra))), flush=True)
