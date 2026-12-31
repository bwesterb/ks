"""Degree and missing-contact check for 056p. Uses only Python's standard library."""
from itertools import combinations, product
from collections import defaultdict, Counter

def signature(h):
    return [tuple(sorted(len(h[a]) for a in row)) for row in h]


def same(h, k):
    """Explicit isomorphism by extending a partial bijection."""
    source, target = signature(h), signature(k)
    rem = set(range(11))
    image = {}

    def visit():
        if not rem:
            return True
        x = max((x for x in range(11) if x not in image),
                key=lambda u: (len(h[u] & image.keys()), len(h[u])))
        for y in list(rem):
            if source[x] != target[y]:
                continue
            if any((u in h[x]) != (v in k[y]) for u, v in image.items()):
                continue
            image[x] = y
            rem.remove(y)
            if visit():
                return True
            rem.add(y)
            del image[x]
        return False

    return visit()


def families():
    """Add one edge at a time, keeping maximum degree three and girth at least five."""
    current = [[set() for _ in range(11)]]
    for w in range(1, 17):
        buckets = defaultdict(list)
        for h in current:
            for a, b in combinations(range(11), 2):
                if max(len(h[a]), len(h[b])) >= 3 or b in h[a]:
                    continue
                if h[a] & h[b] or any(h[t] & h[b] for t in h[a]):
                    continue
                k = [s.copy() for s in h]
                k[a].add(b)
                k[b].add(a)
                block = buckets[tuple(sorted(signature(k)))]
                if not any(same(k, x) for x in block):
                    block.append(k)
        current = [x for block in buckets.values() for x in block]
        if w >= 5:
            yield w,current


# (m, q, R) for each centre type. Type 0 means 00.
ROWS = {
    0: [(0, 0, 15750), (1, 0, 172630), (1, 1, 178305),
        (2, 0, 316260), (2, 1, 319935), (2, 2, 330110),
        (3, 0, 360510), (3, 1, 385065), (4, 0, 384520)],
    10: [(0, 0, 197149), (1, 0, 313630), (1, 1, 327305),
         (2, 0, 409810), (2, 1, 432935), (3, 0, 413690)],
    11: [(0, 0, 307000), (1, 0, 457130), (1, 1, 469805), (2, 0, 468360)],
    20: [(0, 0, 307000), (1, 0, 407480), (1, 1, 401305), (2, 0, 479940)],
    21: [(0, 0, 459000), (1, 0, 536630)],
    22: [(0, 0, 614000)],
}


def options(tag):
    z = tag//10 + tag%10
    for m, q, r in ROWS[tag]:
        yield m, q, z+m+q, r-73990*m-36995*q


def upper(choices):
    # Dynamic upper bound by the exact number of centres of k <= 2.
    values = {0: 0}
    for rows in choices:
        new = {}
        for ell, v in values.items():
            for _, _, k, p in rows:
                t = ell + (k <= 2)
                new[t] = max(new.get(t, 0), v+p)
        values = new
    return max(v+2860*t*(t-1) for t, v in values.items())


def independent_losses(h):
    # For every W, at least loss[W] missing contacts outside W.
    loss = [0]*2048
    for size in (7, 8, 9):
        for chosen in combinations(range(11), size):
            v = set(chosen)
            sharing = sum(len(h[x] & v) for x in v)//2
            if sharing > (size == 7):
                continue
            if any(len(row) == 3 and row <= v for row in h):
                continue
            amount = 2*(size-6)-sharing
            mask = 2047-sum(1 << x for x in v)
            w = mask
            while True:
                loss[w] = max(loss[w], amount)
                if not w:
                    break
                w = (w-1) & mask
    return loss


def demands(h, shared, loss):
    vertices = [i for i in range(11) if len(shared[i]) >= 2]
    for size in range(1, len(vertices)+1):
        for w in combinations(vertices, size):
            allowed = sum(b not in h[a] and not (h[a] & h[b])
                          for a, b in combinations(w, 2))
            yield w, loss[sum(1 << x for x in w)], allowed


def pairable(edges, q, k):
    # Relaxation. Reuse of a pair is allowed by this check.
    positive = [i for i, t in enumerate(q) if t]
    if not positive:
        return True
    i = positive[0]
    for j in positive[1:]:
        a, b = edges[i], edges[j]
        if k[i]+k[j] > 7 or a & b:
            continue
        if any(a & c and b & c for c in edges):
            continue
        if any(a & c and b & d and c & d for c in edges for d in edges):
            continue
        reduced = [t-(v in (i, j)) for v, t in enumerate(q)]
        if pairable(edges, reduced, k):
            return True
    return False


def two_centres(i, j, z, m, q, k):
    # Private saturation on the third ray needs either the
    # centre-neighbour cover or a low-k centre outside the basis.
    possible = (len(k) <= z[i]+z[j]+q[i]+q[j]
                or any(k[h] <= 2 and m[h] > q[h]
                       for h in range(len(k)) if h not in (i, j)))
    for private in range(5 if possible else 4, 2, -1):
        a, b, c = sorted((k[i]-1, k[j]-1, private-2))
        g = 8-a-b-c
        if a >= 1 and g >= (3 if b == 1 else 2 if a == 1 else 0):
            return g
    return 99


def survivors(h):
    edges = [{x, y} for x in range(11) for y in h[x] if y < x]
    w = len(edges)
    r = 33-2*w
    s = sum(len(row)*(len(row)-1)//2 for row in h)
    shared = [tuple(i for i, e in enumerate(edges) if x in e) for x in range(11)]
    tags = []
    for edge in edges:
        a, b = sorted(len(h[x])-1 for x in edge)
        tags.append(10*b+a)
    z = [t//10 + t%10 for t in tags]
    choices = [tuple(options(t)) for t in tags]
    base = 289060*r + 44920*(2*(55-w-s)-2*r) + 86625 - 10**7
    ceiling = base+upper(choices)
    if ceiling < 0:
        return
    loss = independent_losses(h)
    if ceiling < 73990*loss[0]:
        return
    bounds = list(demands(h, shared, loss))
    for selection in product(*choices):
        m, q, k, price = zip(*selection)
        ell = sum(t <= 2 for t in k)
        budget = base+sum(price)+2860*ell*(ell-1)
        if budget < 73990*loss[0] or sum(q)%2 or not pairable(edges, q, k):
            continue
        least = [0]*11
        for x, row in enumerate(shared):
            if len(row) == 3:
                least[x] = 13-sum(k[i] for i in row)
            if len(row) == 2:
                least[x] = two_centres(*row, z, m, q, k)
        required = loss[0]
        for group, outside, allowed in bounds:
            total = sum(least[x] for x in group)
            required = max(required, outside+max(total-allowed, (total+1)//2))
            if 73990*required > budget:
                break
        if 73990*required <= budget:
            yield (tuple(sorted(zip(tags, m, q))), required, budget//73990,
                   budget-73990*required)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts = Counter()
    graph_counts = []
    for w, graphs in families():
        left = [p for h in graphs for p in survivors(h)]
        print(w, len(graphs), len(left))
        counts.update(left)
        graph_counts.append(len(graphs))
    assert graph_counts == [14, 27, 50, 91, 153, 218, 250, 217, 125, 42, 9, 1]
    expected = {
        (((0, 2, 0),)*2 + ((10, 2, 0),)*2 + ((11, 2, 0),), 2, 2, 19345): 1,
        (((0, 2, 0),)*2 + ((20, 2, 0),)*3, 3, 3, 7355): 1,
        (((0, 2, 0), (0, 2, 1)) + ((10, 2, 0),)*2 + ((11, 1, 1),), 2, 2, 18745): 2,
        (((11, 2, 0),)*5, 4, 4, 17425): 1,
        (((22, 0, 0),)*15, 10, 10, 52785): 1,
    }
    assert counts == expected
    for result, n in sorted(counts.items()):
        print(n, result)


if __name__ == '__main__':
    main()
