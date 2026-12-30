"""Reconstruct the only survivor of classify.cpp over Q(a), a^4+2a^2=1."""
from itertools import combinations
from pathlib import Path
import sys

Z = (0, 0, 0, 0)
I = (1, 0, 0, 0)
a = (0, 1, 0, 0)
b = (1, 0, 1, 0)


def mul(p, q):
    r = [0]*7
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    for d in (6, 5, 4):
        r[d-4] += r[d]
        r[d-2] -= 2*r[d]
    return tuple(r[:4])


def dot(u, v):
    return tuple(map(sum, zip(*(mul(x, y) for x, y in zip(u, v)))))


def cross(u, v):
    def entry(i):
        p = mul(u[i-2], v[i-1])
        q = mul(u[i-1], v[i-2])
        return tuple(x-y for x, y in zip(p, q))
    return tuple(entry(i) for i in range(3))


def rays():
    x = {0: (I, Z, Z), 1: (Z, I, Z), 2: (Z, Z, I),
         3: (Z, I, a), 5: (b, Z, I), 11: (I, a, Z)}
    for i, j, k in [(4, 0, 3), (6, 1, 5), (12, 2, 11),
                    (7, 3, 11), (9, 5, 11), (13, 4, 6), (14, 4, 13),
                    (17, 3, 12), (16, 12, 17), (8, 3, 7), (10, 5, 9),
                    (15, 6, 13), (18, 14, 16), (19, 10, 15)]:
        x[i] = cross(x[j], x[k])
    assert len(x) == 20
    assert all(v != (Z, Z, Z) for v in x.values())
    assert all(cross(x[i], x[j]) != (Z, Z, Z) for i, j in combinations(x, 2))
    return x


def check(path):
    # The first 15 labels refer to active rays. The next four are their
    # pair completions, and the last is the state.
    order = [6, 13, 5, 9, 14, 16, 7, 3, 1, 4, 11, 0, 2, 12, 17, 15, 10, 18, 8, 19]
    rec, = [line for line in Path(path).read_text().splitlines() if line.startswith("SURVIVOR ")]
    n, k, *adj = map(int, rec.split()[1:])
    assert (n, k, len(adj)) == (15, 4, 15)
    reduced = {(i, j) for i, j in combinations(range(n), 2) if adj[i] >> j & 1}
    assert [sum(1 << (u+v-i) for u, v in reduced if i in (u, v))
            for i in range(n)] == adj
    graph = set(reduced)
    for i in range(k):
        graph.update([(2*i, n+i), (2*i+1, n+i), (n+i, n+k)])
    x = rays()
    assert graph == {(i, j) for i, j in combinations(range(20), 2)
                     if dot(x[order[i]], x[order[j]]) == Z}
    active = order[:n]
    contexts = [set(active[2*i:2*i+2]) for i in range(k)]
    contexts += [{active[i], active[j], active[l]} for i, j, l in combinations(range(n), 3)
                 if {(i, j), (j, l), (i, l)} <= reduced]
    assert len(contexts) == 11
    # Exactly these contexts span the state.
    pairs = [{active[i], active[j]} for i, j in reduced
             if dot(cross(x[active[i]], x[active[j]]), x[19]) == Z]
    assert len(pairs) == 4 and all(e in contexts for e in pairs)
    edges = [{active[i], active[j]} for i, j in reduced]
    extra, = [e for e in edges if not any(e <= r for r in contexts)]
    assert extra == {3, 17}
    # Count assignments that violate exactly one of the conditions.
    missing = [0]*len(contexts)
    both = 0
    for mask in range(1 << n):
        ones = {v for i, v in enumerate(active) if mask >> i & 1}
        if any(e <= ones for e in edges if e != extra):
            continue
        failures = [i for i, t in enumerate(contexts) if t.isdisjoint(ones)]
        if extra <= ones:
            both += int(not failures)
        elif not failures:
            raise AssertionError('colouring')
        elif len(failures) == 1:
            missing[failures[0]] += 1
    assert min(missing) > 0 and both > 0
    print("Omitting each context:", list(zip([sorted(t) for t in contexts], missing)))
    print("Omitting the sole extra pair:", both)
    print("All checks passed")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check(sys.argv[1])
