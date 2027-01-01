"""101zk. Incidences at an external pole with T=14, t=6."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
import sys

from external_frames import R, PAIRS, intersection_graphs


U, P, EXTRA, EXTRA_REPEAT, EXTRA_MATE, SINGLE, REPEAT, SAME, CROSS = range(9)
EXTRA_BOTH, EMPTY, SINGLE_EXTRA, REPEAT_EXTRA, SAME_EXTRA, SAME_EXTRA_BOTH, CROSS_BOTH = range(9, 16)

SLACK = (0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 2)
DIFF = (-1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2)
UNPAIRED = {U, EXTRA, EXTRA_REPEAT, EXTRA_MATE, EXTRA_BOTH}
REPEATED = {EXTRA_REPEAT, REPEAT, REPEAT_EXTRA}
SAME_LABEL = {U, SAME, EXTRA_MATE, EXTRA_BOTH, SAME_EXTRA, SAME_EXTRA_BOTH}
EXCHANGE_LABELS = {P, CROSS_BOTH, EMPTY}
SORT_LOCATIONS = {U, P, SAME, EXTRA_BOTH, SAME_EXTRA_BOTH, CROSS_BOTH} | REPEATED


def raw_groups(kind, edges, adj):
    if kind in REPEATED:
        locations = edges
    elif kind == EMPTY:
        locations = [(-1, -1)]
    elif kind in (EXTRA, SINGLE, SINGLE_EXTRA):
        locations = [(i, -1) for i in R]
    elif kind in SORT_LOCATIONS:
        locations = PAIRS
    else:
        locations = list(permutations(R, 2))

    for x, y in locations:
        if kind in SAME_LABEL and y in adj[x]:
            continue
        for s in range(2 if kind == U else 1, 5):
            for r in ([0] if kind in UNPAIRED else range(1, 5)):
                if kind == EMPTY and s > r:
                    continue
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
    if kind == EMPTY:
        return row
    i, j = z[x], -1 if y < 0 else z[y]
    if i > j and kind in SORT_LOCATIONS:
        i, j = j, i
        if kind in EXCHANGE_LABELS:
            s, r = r, s
    return (kind, i, j, s, r, together)


def settings(n, edges, adj, aut):
    p = len(edges)
    rows = {}
    identity = R

    def options(kind):
        if kind not in rows:
            rows[kind] = sorted(raw_groups(kind, edges, adj))
        return rows[kind]

    # The p = 0 case has just the four ordinary groups U.
    slack = n-27 if p else 0
    for extra in range(slack+1):
        for ex in combinations_with_replacement(range(2, 16), extra):
            if sum(SLACK[i] for i in ex) > slack:
                continue
            a = 34-n-p+sum(DIFF[i] for i in ex)
            if a < 0:
                continue
            for q in range(5):
                kinds = [U]*a + [P]*q + list(ex)
                minimum = [0]*(len(kinds)+1)
                for i in reversed(range(len(kinds))):
                    minimum[i] = minimum[i+1] + (1 if kinds[i] in UNPAIRED and kinds[i] != U else 2)
                if minimum[0] > 8:
                    continue
                nlabels = len(kinds)+sum(k not in UNPAIRED for k in kinds)
                if nlabels < 3 or nlabels > n-19:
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
                        if kind in REPEATED:
                            if any(z[0] in REPEATED and z[1:3] == (x,y) for z in chosen):
                                continue
                        elif kind != EMPTY:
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

                yield from visit((), 8, list(map(len, adj)), 0)


def record(n, edges, settings):
    slots = [[] for _ in range(14)]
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
        elif kind in (EXTRA_REPEAT, REPEAT_EXTRA):
            fixed.append((h, repeat[x, y]))
        elif kind != EMPTY:
            fixed.append((h, add(x)))
            if kind in (EXTRA_MATE, SAME_EXTRA):
                add(y, j)
            if kind == CROSS:
                add(y, j+s)
            if kind in (EXTRA_BOTH, SAME_EXTRA_BOTH, CROSS_BOTH):
                fixed.append((k if kind == CROSS_BOTH else h, add(y)))
        j += s+r
    assert j == 14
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

    return [n, 14, mask(labels), *map(mask, slots), *map(mask, extra),
            *map(mask, forbid)]


def generate(n, pmin=0, pmax=6):
    counts = Counter()
    for p in range(pmin, pmax+1):
        if p == 0 and n < 30:
            continue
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
    assert n in (27, 28, 29, 30)
    for record_row in generate(*map(int, sys.argv[1:])):
        print(*record_row)
