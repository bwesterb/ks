"""Exact alternating rings and possible single breaks in the two example systems."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'connectivity'))
import quadrant_cycles as qc


def steps(graph, bases, phases):
    # Tail x of an old arrow x -> v may be replaced by any other neighbour of v.
    def cut(x, v):
        assert phases[x] != phases[v]
        return int(phases[x] > phases[v])

    for index, base in enumerate(bases):
        cycle = sorted(base, key=phases.__getitem__)
        for i, v in enumerate(cycle):
            x = cycle[i-1]
            for y in graph[v]:
                if y != x:
                    yield x, y, cut(y, v) - cut(x, v), (index, x, v)


def shortest(n, arcs):
    # For each source and end, store minimum cost and one witness in exactly k steps.
    labels = [{i: (0, ())} for i in range(n)]
    for k in range(1, n+1):
        nxt = [{} for _ in range(n)]
        for x, y, cost, tag in arcs:
            dst = nxt[y]
            for s, (val, path) in labels[x].items():
                t = cost+val
                if s not in dst or t < dst[s][0]:
                    if y == s and t < 0:
                        return path + (tag,)
                    dst[s] = (t, path + (tag,))
        labels = nxt
    return ()


def potential(n, arcs, removed):
    # A missing arrow prevents a negative ring exactly if the inequalities
    # without that arrow admit a potential.
    f = [0]*n
    for _ in range(n):
        change = False
        for x, y, cost, tag in arcs:
            if tag != removed and f[y] > f[x] + cost:
                f[y] = f[x] + cost
                change = True
        if not change:
            return f
    return None


def check_pole(graph, bases, phases):
    n = len(graph)
    arcs = list(steps(graph, bases, phases))
    ring = shortest(n, arcs)
    k = len(ring)
    assert 6 <= k <= n
    assert len({x for _, x, _ in ring}) == len({v for _, _, v in ring}) == k
    changed = [(ring[(i+1) % k][1], v) for i, (_, _, v) in enumerate(ring)]
    costs = {(x, y, tag): a for x, y, a, tag in arcs}
    assert sum(costs[tag[1], y, tag] for tag, (y, _) in zip(ring, changed)) < 0

    def choose(f, skip=None):
        # Integral endpoints b(x)=f(x). Starts a(v) follow all incoming ends.
        a = [max(f[x] - int(phases[x] > phases[v]) for x in graph[v] if (x, v) != skip)
             for v in range(n)]
        return {v for v in range(n) if f[v] > a[v]}

    possible = set()
    for tag in ring:
        f = potential(n, arcs, tag)
        if f is None:
            continue
        possible.add(tag[0])
        chosen = choose(f)
        assert all(not (graph[v] & chosen) for v in chosen)
        missing = [j for j, b in enumerate(bases) if not chosen.intersection(b)]
        assert missing == [tag[0]]

    contacts = set()
    new_arcs = [(x, y, a, (y, v)) for x, y, a, (_, _, v) in arcs]
    for e in changed:
        u, v = e
        if graph[u] & graph[v]:
            continue
        f = potential(n, new_arcs, e)
        if f is None:
            continue
        chosen = choose(f, e)
        assert all(len(chosen.intersection(b)) == 1 for b in bases)
        bad = {(i, j) for i in chosen for j in graph[i] & chosen if i < j}
        assert bad == {tuple(sorted(e))}
        contacts.add(e)
    assert len({u for u, _ in contacts}) == len({v for _, v in contacts}) == len(contacts)
    return k, possible, contacts


def hit(graph, bases):
    if not bases:
        return True
    b = min(bases, key=len)
    return any(hit(graph, [r-graph[i] for r in bases if i not in r]) for i in b)


def essential(graph, bases):
    rows = list(map(set, bases))
    assert not hit(graph, rows)
    b = {j for j in range(len(rows)) if hit(graph, rows[:j]+rows[j+1:])}
    e = set()
    for i in range(len(graph)):
        for j in graph[i]:
            if j <= i or graph[i] & graph[j]:
                continue
            g = [set(a) for a in graph]
            g[i].remove(j)
            g[j].remove(i)
            if hit(g, rows):
                e.add((i, j))
    return b, e


def check(name):
    rays, g = qc.read(name+'.txt')
    n = len(rays)
    bases = [(x, y, z) for x in range(n) for y in g[x] if x < y
             for z in g[x] & g[y] if y < z]
    lengths, holes, freq = Counter(), Counter(), Counter()
    sizes, cf = Counter(), Counter()
    b0, e0 = essential(g, bases)
    for p in qc.chambers(rays):
        k, possible, edges = check_pole(g, bases, qc.quadrants(rays, range(n), p))
        lengths[k] += 1
        holes[len(possible)] += 1
        freq.update(possible)
        sizes[len(edges)] += 1
        cf.update(tuple(sorted(e)) for e in edges)
    assert set(freq) <= b0 and set(cf) <= e0
    print(name, len(bases), lengths.total())
    print('necessary, detected', len(b0), len(freq), len(e0), len(cf))
    print('possible broken contacts', sorted(sizes.items()))
    print('contact frequencies', sorted(cf.get(e, 0) for e in e0))
    print('shortest', sorted(lengths.items()))
    print('possible missed bases', sorted(holes.items()))
    print('frequencies', sorted(freq.get(j, 0) for j in range(len(bases))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    for s in ('ck31', 'peres33'):
        check(s)
