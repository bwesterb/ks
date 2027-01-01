"""101zj. Incidences at an external pole with T=15, t=6."""
from collections import Counter
from itertools import combinations, permutations
import sys

R = tuple(range(6))
PAIRS = tuple(combinations(R, 2))
PERMS = tuple(permutations(R))


def image(edges, perm):
    return tuple(sorted(tuple(sorted((perm[i], perm[j]))) for i, j in edges))


def intersection_graphs(p):
    for edges in combinations(PAIRS, p):
        adj = [set() for _ in R]
        for x, y in edges:
            adj[x].add(y)
            adj[y].add(x)
        if max(map(len, adj)) > 3:
            continue
        if any(len(adj[i] & adj[j]) > (0 if j in adj[i] else 1)
               for i, j in PAIRS):
            continue
        if any(image(edges, z) < edges for z in PERMS):
            continue
        aut = [z for z in PERMS if image(edges, z) == edges]
        yield edges, adj, aut


# U is an ordinary unpaired group. P is a paired group with one
# anchor occurrence per label. Every other group costs a slack unit.
U, P, EXTRA, EXTRA_REPEAT, EXTRA_MATE, SINGLE, REPEAT, SAME, CROSS = range(9)
EXCEPTIONS = range(2, 9)
UNPAIRED = {U, EXTRA, EXTRA_REPEAT, EXTRA_MATE}
SURPLUS = {EXTRA, EXTRA_REPEAT, SINGLE, REPEAT, CROSS}
REPEATED = {EXTRA_REPEAT, REPEAT}


def raw_groups(kind, edges, adj):
    # A row gives the two anchor locations, side counts and a bit
    # for using both slots in one side. The -1 means no second anchor.
    if kind in REPEATED:
        locations = edges
    elif kind in (EXTRA, SINGLE):
        locations = [(i, -1) for i in R]
    elif kind in (P, EXTRA_MATE, CROSS):
        locations = list(permutations(R, 2))
    else:
        locations = PAIRS

    for x, y in locations:
        if kind in (U, SAME, EXTRA_MATE) and y in adj[x]:
            continue
        for s in range(2 if kind == U else 1, 5):
            for r in ([0] if kind in UNPAIRED else range(1, 5)):
                if kind in (U, SAME):
                    for together in (0, 1):
                        if not together and s < 2:
                            continue
                        if together and adj[x] & adj[y]:
                            continue
                        yield (kind, x, y, s, r, together)
                else:
                    yield (kind, x, y, s, r, 0)


def relabel(row, z):
    kind, x, y, s, r, together = row
    i, j = z[x], -1 if y < 0 else z[y]
    if i > j and kind in (U, P, SAME, EXTRA_REPEAT, REPEAT):
        i, j = j, i
        if kind == P:
            s, r = r, s
    return (kind, i, j, s, r, together)


def settings(n, edges, adj, aut):
    p = len(edges)
    rows = {}
    identity = R

    def options(kind):
        if kind not in rows:
            rows[kind] = sorted(t for t in raw_groups(kind, edges, adj)
                                if relabel(t, identity) == t)
        return rows[kind]

    # Sum of 9 sides and N = 36 - p + number of labels minus
    # distinct anchors on sides. U contributes -1 to the difference.
    for extra in [None] + (list(EXCEPTIONS) if n == 30 else []):
        a = 36 - n - p + int(extra in SURPLUS)
        if a < 0:
            continue
        for q in range(4):
            kinds = [U]*a + [P]*q + ([] if extra is None else [extra])
            minimum = [0]*(len(kinds)+1)
            for i in reversed(range(len(kinds))):
                minimum[i] = minimum[i+1] + (1 if kinds[i] in (EXTRA, EXTRA_REPEAT, EXTRA_MATE) else 2)
            if minimum[0] > 9:
                continue
            nlabels = a + 2*q
            if extra is not None:
                nlabels += 1 if extra in UNPAIRED else 2
            if nlabels < 3:
                continue

            def visit(chosen, left, degree, start):
                i = len(chosen)
                if i == len(kinds):
                    if left == 0:
                        yield chosen
                    return
                kind = kinds[i]
                opt = options(kind)
                for pos in range(start, len(opt)):
                    row = opt[pos]
                    _, x, y, s, r, together = row
                    m = left - s - r
                    if m < minimum[i+1] or (i+1 == len(kinds) and m):
                        continue
                    d = degree[:]
                    if kind not in REPEATED:
                        if d[x] >= 3 or (y >= 0 and d[y] >= 3):
                            continue
                        d[x] += 1
                        if y >= 0:
                            d[y] += 1
                    cur = chosen + (row,)
                    if any(tuple(sorted(relabel(w, z) for w in cur)) < cur
                           for z in aut if z != identity):
                        continue
                    j = pos if i+1 < len(kinds) and kinds[i+1] == kind else 0
                    yield from visit(cur, m, d, j)

            yield from visit((), 9, list(map(len, adj)), 0)


def record(n, edges, settings):
    slots = [[] for _ in range(15)]
    labels, fixed = [], []

    def add(*js):
        nonlocal used
        for j in js:
            slots[j].append(used)
        used += 1
        return used-1

    used = 0
    repeat = {(x, y): add(x, y) for x, y in edges}
    j = 6
    for kind, x, y, s, r, together in settings:
        h = add(*range(j, j+s))
        labels.append(h)
        if r:
            k = add(*range(j+s, j+s+r))
            labels.append(k)
            fixed.append((h, k))
        if kind in (U, SAME):
            add(x, j)
            add(y, j+1-together)
        elif kind == P:
            add(x, j)
            add(y, j+s)
        elif kind == SINGLE:
            add(x, j)
        elif kind == REPEAT:
            slots[j].append(repeat[x, y])
        elif kind == EXTRA_REPEAT:
            fixed.append((h, repeat[x, y]))
        else:
            assert kind in (EXTRA, EXTRA_MATE, CROSS)
            fixed.append((h, add(x)))
            if kind == EXTRA_MATE:
                add(y, j)
            if kind == CROSS:
                add(y, j+s)
        j += s+r
    assert j == 15
    for j, f in enumerate(slots):
        while len(f) < 3:
            add(j)
        assert len(f) == 3 and len(set(f)) == 3
    assert used == n

    adj = [set() for _ in range(n)]
    extra = [set() for _ in range(n)]
    for f in slots:
        for x, y in combinations(f, 2):
            adj[x].add(y)
            adj[y].add(x)
    for x, y in fixed:
        assert y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
        extra[x].add(y)
        extra[y].add(x)
    for x in range(n):
        for y in range(x):
            if len(adj[x] & adj[y]) > int(y not in extra[x]):
                return

    # All horizontal incidences are now fixed.
    forbid = [set() for _ in range(n)]
    for x in labels:
        for y in range(n):
            if x != y and y not in adj[x]:
                forbid[x].add(y)
                forbid[y].add(x)

    def mask(s):
        return sum(1 << x for x in s)

    return [n, 15, mask(labels), *map(mask, slots), *map(mask, extra),
            *map(mask, forbid)]


def generate(n):
    counts = Counter()
    for p in range(1, 7):
        for edges, adj, aut in intersection_graphs(p):
            tot = 0
            for t in settings(n, edges, adj, aut):
                row = record(n, edges, t)
                if row is not None:
                    counts[p] += 1
                    tot += 1
                    yield row
            print(p, edges, tot, file=sys.stderr, flush=True)
    print(n, counts, sum(counts.values()), file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    n = int(sys.argv[1])
    assert n in (29, 30)
    for record_row in generate(n):
        print(*record_row)
