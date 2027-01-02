"""081h. The component incidence graph and its short cycles on Conway–Kochen."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from rational_pentagons import dot, pentagons


def val(x, p):
    def order(n):
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        return k
    if not x:
        return 0  # Only negative valuations enter the distances.
    return order(x.numerator) - order(x.denominator)


def check(V):
    n = len(V)
    lab = [{1: 'A', 5: 'B', 2: 'C', 6: 'D', 3: 'W'}[dot(x, x)] for x in V]
    m = [[Fraction(dot(x, y)**2, dot(x, x)*dot(y, y)) for y in V] for x in V]
    rays = set(range(n))
    adj = [{j for j in rays if not m[i][j]} for i in rays]
    frames = list({frozenset({i, j} | (adj[i] & adj[j]))
                   for i in rays for j in adj[i]})
    assert all(len(f) in (2, 3) for f in frames)
    red = {i for i in rays if lab[i] in 'ADW'}
    blue = rays-red

    def components(part):
        graph = {i: set() for i in part}
        for j, f in enumerate(frames, n):
            if f & part:
                graph[j] = f & part
                for i in graph[j]:
                    graph[i].add(j)
        result = []
        todo = set(graph)
        while todo:
            x = min(todo)
            comp = set()
            q = [x]
            while q:
                t = q.pop()
                if t in comp:
                    continue
                comp.add(t)
                q.extend(graph[t])
            todo -= comp
            assert sum(len(graph[t]) for t in comp) == 2*len(comp)-2
            result.append((comp, graph))
        return result

    def gap(f, g, p):
        # A missing axis cannot increase the maximum. Use the row or
        # column sum of squares in the orthogonal transition matrix.
        return max([0] + [-val(m[x][y], p) for x in frames[f-n] for y in frames[g-n]])

    def distance(piece, f, g, p):
        comp, graph = piece
        assert f in comp and g in comp
        q = deque([(f, [f])])
        while q:
            a, path = q.popleft()
            if a == g:
                fs = path[::2]
                length = sum(gap(u, v, p) for u, v in zip(fs, fs[1:]))
                assert gap(f, g, p) == length
                assert gap(f, g, 8-p) == 0
                return len(fs)-1, length
            for b in graph[a]:
                if b not in path:
                    q.append((b, path+[b]))
        raise AssertionError('disconnected')

    R, S = components(red), components(blue)
    for group, p in ((R, 5), (S, 3)):
        for piece in group:
            for f, g in combinations(piece[0]-rays, 2):
                distance(piece, f, g, p)

    def label(piece):
        return ''.join(sorted(lab[x] for x in piece[0] & rays))

    cell = {}
    for i, a in enumerate(R):
        for j, b in enumerate(S):
            common = a[0] & b[0]
            assert len(common) <= 1
            if common:
                cell[i, j], = common
    assert len(cell) == sum(bool(f & red and f & blue) for f in frames)
    assert len(cell)-len(R)-len(S) == sum(len(f)-1 for f in frames)-n
    print('rows', sorted(map(label, R)), 'columns', sorted(map(label, S)))
    print('crossings', len(cell))
    lengths = Counter()
    for i, j in combinations(range(len(R)), 2):
        for k, l in combinations(range(len(S)), 2):
            keys = [(i, k), (i, l), (j, k), (j, l)]
            if not all(key in cell for key in keys):
                continue
            a, b, c, d = [cell[key] for key in keys]
            u, x = distance(R[i], a, b, 5)
            v, y = distance(R[j], c, d, 5)
            w, z = distance(S[k], a, c, 3)
            t, h = distance(S[l], b, d, 3)
            assert x == y and z == h and z > 0
            assert u+v+w+t >= 5
            lengths[u+v+w+t] += 1
    print('rectangles by number of pivots', sorted(lengths.items()))
    assert lengths[5] == sum(1 for _ in pentagons(V))


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    V = [tuple(map(int, line.split()[::2])) for line in source.read_text().splitlines()[1:]]
    assert len(V) == 31
    check(V)
