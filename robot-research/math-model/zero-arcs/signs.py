"""Projection sign test for the last eight-context cases of 027b."""
from functools import lru_cache
from itertools import combinations, product

assert __debug__


@lru_cache(None)
def transpose(matrix):
    return tuple(zip(*matrix))


@lru_cache(None)
def endpoint(matrix):
    return next(((i, j) for i, row in enumerate(matrix)
                 for j, a in enumerate(row) if a == 0), None)


def valid_rows(matrix):
    for row in matrix:
        if 1 not in row:
            return False
    if len(matrix[0]) == 3:
        for u, v in combinations(matrix, 2):
            signs = {x*y for x, y in zip(u, v)}
            if not {-1, 1} <= signs:
                return False
    return True


@lru_cache(None)
def matrices(r, c, contact=True):
    out = []
    for z in range(r*c) if contact else [-1]:
        for signs in product([-1, 1], repeat=r*c-int(contact)):
            if r == c == 2 and signs.count(-1) > 1-int(contact):
                continue
            entries = list(signs)
            if contact:
                entries.insert(z, 0)
            m = tuple(tuple(entries[i:i+c]) for i in range(0, r*c, c))
            if valid_rows(m) and valid_rows(transpose(m)):
                out.append(m)
    return tuple(out)


def projection(AB, BC, AC):
    if len(BC) == 2:
        return True
    for i, row in enumerate(AB):
        for j, column in enumerate(transpose(BC)):
            terms = {-AC[i][j], *(x*y for x, y in zip(row, column))}
            if terms != {0} and not {-1, 1} <= terms:
                return False
    return True


@lru_cache(None)
def triangle(AB, AC, BC):
    return (projection(AB, BC, AC)
            and projection(transpose(AB), AC, BC)
            and projection(AC, transpose(BC), AB))


@lru_cache(None)
def compatible(PA, PB):
    return frozenset(m for m in matrices(3, 3) if triangle(PA, PB, m))


# Number labels in the ith context 3i, 3i+1, and optionally 3i+2.
def extend(graph, i, j, m):
    pair = endpoint(m)
    if pair is None:
        return graph
    x, y = 3*i+pair[0], 3*j+pair[1]
    if any(graph[u] & graph[y] for u in graph[x]):
        return None
    h = graph.copy()
    h[x] = graph[x] | {y}
    h[y] = graph[y] | {x}
    return h


def first_rows(b, missing, graph):
    pairs = list(combinations(range(b), 2))

    def visit(k, fixed, cells, g):
        if k == len(pairs):
            yield cells, g
            return
        i, j = pairs[k]
        contact = (i,j) not in missing
        for m in matrices(2, 2, contact):
            known = fixed
            if contact:
                x, y = endpoint(m)
                if (x == 1 and i not in fixed) or (y == 1 and j not in fixed):
                    continue
                known = fixed | {i, j}
            h = extend(g, i, j, m)
            if h is not None:
                yield from visit(k+1, known, {**cells, (i,j):m}, h)

    yield from visit(0, set(), {}, graph)


def profiles(b, cells, graph):
    def visit(t, used, g):
        i = len(t)
        if i == b:
            yield t
            return
        for m in matrices(2, 3):
            y = endpoint(m)[1]
            if y > used:
                continue
            if any(not triangle(cells[j,i], t[j], m) for j in range(i)):
                continue
            h = extend(g, i, b, m)
            if h is not None:
                yield from visit(t+(m,), max(used, y+1), h)

    yield from visit((), 0, graph)


def classify(b, full, missing):
    graph = [set() for _ in range(3*(b+full))]
    for i in range(b+full):
        vertices = set(range(3*i, 3*i+(2 if i < b else 3)))
        for v in vertices:
            graph[v] = vertices - {v}
    counts = [0]*(full+1)
    for cells, g in first_rows(b, missing, graph):
        counts[0] += 1
        choices = list(profiles(b, cells, g))
        # A profile may be reused, hence the diagonal is included.
        options = {}
        for i, a in enumerate(choices):
            for j in range(i, len(choices)):
                s = compatible(a[0], choices[j][0])
                for k in range(1, b):
                    s = s & compatible(a[k], choices[j][k])
                    if not s:
                        break
                if s:
                    options[i,j] = s

        def append_full(ids, signs, h):
            d = len(ids)
            counts[d] += int(d > 0)
            if d == full:
                return
            start = ids[-1] if ids else 0
            for z in range(start, len(choices)):
                if any((u,z) not in options for u in ids):
                    continue
                aug = h
                for i, m in enumerate(choices[z]):
                    aug = extend(aug, i, b+d, m)
                    if aug is None:
                        break
                if aug is None:
                    continue

                def connect(col, a):
                    i = len(col)
                    if i == d:
                        append_full(ids+(z,), signs+(col,), a)
                        return
                    for m in options[ids[i],z]:
                        if any(not triangle(signs[i][j], col[j], m) for j in range(i)):
                            continue
                        larger = extend(a, b+i, b+d, m)
                        if larger is not None:
                            connect(col+(m,), larger)

                connect((), aug)

        append_full((), (), g)
    return counts


if __name__ == '__main__':
    print([len(matrices(*a)) for a in [(2,2), (2,2,False), (2,3), (3,3)]])
    for b, full, missing in [(3,4,[]), (3,5,[(0,1)]),
                             (4,3,[(0,1)]), (4,4,[(0,1),(2,3)])]:
        counts = classify(b, full, missing)
        print(b, full, missing, counts, flush=True)
        assert not counts[-1]
