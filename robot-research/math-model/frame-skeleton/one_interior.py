"""095f. One interior basis among fifteen interior directions."""
from collections import Counter
from itertools import combinations, product
import lzma
from math import isqrt
from pathlib import Path
import os
import subprocess
import sys
import tempfile

import side_order as pipeline
import eleven_sides as s
import recover13 as q
import recover14 as r


HERE = Path(__file__).resolve().parent
DATA = HERE/'one_interior.xz'
SYSTEMS = HERE/'one_interior.txt'
COUNTS = {6: (1, 157, 141), 7: (7, 175, 132),
          8: (49, 683, 352), 9: (303, 1729, 877)}


def replay(rows):
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        pipeline.compile_all(w)
        src = (HERE/'side_graphs.cpp').read_text()
        src = pipeline.replace(src, '    // Only the first z',
                               '    if(t==1)return;\n    // Only the first z')
        (w/'graphs1.cpp').write_text(src)
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        w/'graphs1.cpp', '-o', w/'graphs1'], check=True)
        for k, (n, m, l) in COUNTS.items():
            raw = subprocess.check_output([w/'graphs1', str(k)]).splitlines()
            graphs = [g for g in raw if sum((c-63).bit_count() for c in g[1:]) == k+3]
            assert len(graphs) == n
            target = w/'input.g6'
            target.write_bytes(b''.join(g+b'\n' for g in graphs))
            print("starting", k, n, flush=True)
            _, count, actual = pipeline.stream(w, target)
            print(k, n, count, len(actual), flush=True)
            assert count == m and len(actual) == l
            assert Counter(rows[k]) == Counter(actual)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mul(a, r):
    return tuple(x*r for x in a)


def integer(x):
    return tuple((v, 0) for v in x)


def rational(v):
    assert all(not b for a, b in v)
    return tuple(a for a, b in v)


def frame(A, B, C):
    """All ordered bases u,v,w perpendicular to A,B,C respectively."""
    assert dot(A, B)
    x = next(w for e in ((1, 0, 0), (0, 1, 0)) if any(w := cross(A, e)))
    y = cross(A, x)

    def form(u):
        return dot(B, u)*dot(C, u)-dot(B, C)*dot(u, u)

    if not form(x):
        x, y = (y, x) if form(y) else (add(x, y), y)
    a, c = form(x), form(y)
    assert a
    b = form(add(x, y))-a-c
    D = b*b-4*a*c
    if D < 0:
        return
    n = isqrt(D)
    for sign in ([1, -1] if D else [1]):
        base = add(mul(x, -b), mul(y, 2*a))
        if n*n == D:
            u = q.normal(integer(add(base, mul(x, sign*n))))
        else:
            d = isqrt(D//2)
            assert 2*d*d == D
            u = q.normal(tuple(zip(base, mul(x, sign*d))))
        v = q.cross(u, integer(B))
        w = q.cross(u, v)
        assert q.perpendicular(u, integer(A)) and q.perpendicular(w, integer(C))
        yield u, v, w


def pairs(bits):
    assert int(bits) >> 105 == 0
    return [(j, i) for i in range(1, 15) for j in range(i)
            if int(bits) >> (i*(i-1)//2+j) & 1]


def decode(v):
    def entry(j):
        assert j
        x = (1 if j > 0 else -1) << ((abs(j)-1)//2)
        return (x, 0) if j % 2 else (0, x)
    return q.normal(tuple(map(entry, v)))


OLD = [(kind, [frozenset(map(decode, y)) for y in copies])
       for kind, copies in r.TYPES[:3]]


def analyse(line, found):
    name, colours, *bits = line.split()
    adj = s.read_graph(name)
    labels = list(map(int, colours))
    constraints = list(map(pairs, bits))
    assert len(constraints) == 4
    sides = [(i, j) for i in range(15) for j in adj[i]
             if i > j and not adj[i] & adj[j]]
    assert all(adj) and sum(map(len, adj)) == 2*(len(sides)+3)
    for i, j in sides:
        constraints[labels[i] ^ labels[j]].append((i, j))

    fixed = {i: decode(v) for i, v in r.fixed_by_index(line, distinct=False).items()}
    while True:
        rays = frozenset(fixed.values())
        if len(rays) < len(fixed):
            return "duplicate"
        required = [set() for i in labels]
        for k, entries in enumerate(constraints):
            for i, j in entries:
                if i not in fixed:
                    i, j = j, i
                if i not in fixed:
                    continue
                x = fixed[i]
                if k:
                    x = q.cross(x, s.AXES[k])
                    if labels[i] ^ labels[j] not in (0, k):
                        x = q.cross(x, s.AXES[k])
                required[j].add(x)
                assert j not in fixed or q.perpendicular(x, fixed[j])
        for i, needs in enumerate(required):
            if i not in fixed and len(needs) >= 2:
                v = q.cross(*sorted(needs)[:2])
                if not all(map(any, v)):
                    return "plane"
                fixed[i] = v
        if len(fixed) == len(rays):
            break

    for kind, copies in OLD:
        if any(D <= rays for D in copies):
            return kind
    if len(rays) == 15:
        found.add(s.canonical(rays))
        return "fixed"
    if len(rays) == 11:
        # The double root in the hand calculation.
        assert (10, 9) in sides and labels[10] ^ labels[9] == 1
        assert integer((1, -1, 0)) in required[9]
        assert integer((1, 0, -2)) in required[10]
        assert fixed[12] == integer((1, 1, -1))
        return "double"
    assert len(rays) == 12
    free = sorted(set(range(15)) - set(fixed))
    assert all(adj[i] == set(free)-{i} and len(required[i]) == 1 for i in free)
    supports = [rational(next(iter(required[i]))) for i in free]
    for tri in frame(*supports):
        if not all(all(map(any, z)) for z in tri):
            continue
        X = rays | set(tri)
        if len(X) == 15:
            found.add(s.canonical(X))
    return "triangle"


def analyse_all(rows):
    found, result = set(), set()
    counts = Counter(analyse(row, found) for k in sorted(rows) for row in rows[k])
    print("records", counts, "interior sets", len(found), flush=True)
    assert counts == {"ck31": 967, "peres33": 270, "I34": 92, "plane": 16,
                      "duplicate": 1, "fixed": 134, "double": 2, "triangle": 20}
    assert len(found) == 57
    sizes = Counter()
    for X in sorted(found):
        X = frozenset(X)
        for B, critical in s.minimal_planes(X):
            sizes[len(B)+15, critical] += 1
            if critical:
                result.add(s.canonical(X | B))
    print("minimal extensions", sizes)
    assert sizes == {(34, False): 27, (36, False): 23, (34, True): 5,
                     (35, True): 1, (36, True): 2}
    assert len(result) == 8
    return result


def data():
    by_size = {k: [] for k in COUNTS}
    with lzma.open(DATA, "rt", encoding="ascii") as f:
        for line in f:
            g = line.split()[0]
            m = sum((ord(c)-63).bit_count() for c in g[1:])
            by_size[m-3].append(line.strip())
    assert all(len(by_size[k]) == v[2] for k, v in COUNTS.items())
    return by_size


def adjacency(X):
    return [{j for j, y in enumerate(X) if q.perpendicular(x, y)} for x in X]


def description(X):
    U = [x for x in X if all(map(any, x))]
    A = adjacency(U)
    B = adjacency(X)
    sides = sum(not all(map(any, q.cross(U[i], U[j])))
                for i, j in combinations(range(len(U)), 2) if i in A[j])
    m, e = sum(map(len, A))//2, sum(map(len, B))//2
    triples = sum(len(B[i] & B[j]) for i in range(len(X)) for j in B[i])//6
    assert len(U) == 15 and m >= sides+3
    assert sum(len(A[i] & A[j]) for i in range(15) for j in A[i]) == 6
    return len(X), sides, m, e, triples


def serialise(result):
    blocks = []
    for i, X in enumerate(sorted(result, key=lambda a: (description(a), a))):
        title = ' '.join(map(str, (chr(65+i), *description(X))))
        lines = [' '.join(str(t) for v in x for t in v) for x in X]
        blocks.append('\n'.join([title, *lines]))
    return '\n\n'.join(blocks)+'\n'


def check_critical(A):
    bases = [frozenset((i, j, k)) for i, a in enumerate(A)
             for j in a if i < j for k in a & A[j] if j < k]

    def colourable(left, off=frozenset()):
        if not left:
            return True
        b = min(left, key=lambda b: len(b-off))
        return any(colourable([t for t in left if v not in t], off | A[v])
                   for v in b-off)

    assert not colourable(bases)
    assert all(colourable([b for b in bases if i not in b]) for i in range(len(A)))


def ordered_graph(A):
    """Degree refinement happens to distinguish every vertex on these inputs."""
    c = list(map(len, A))
    for _ in A:
        sig = [(x, tuple(sorted(c[j] for j in a))) for x, a in zip(c, A)]
        table = {v: i for i, v in enumerate(sorted(set(sig)))}
        c = [table[t] for t in sig]
        if len(set(c)) == len(A):
            break
    assert len(set(c)) == len(A)
    return tuple(sorted((i, tuple(sorted(c[j] for j in a))) for i, a in zip(c, A)))


def placements(X, A):
    Y = {q.normal(integer(x)) for x in product(range(-1, 2), repeat=3) if any(x)}
    assert Y <= set(X)
    fixed = {i for i, v in enumerate(X) if v in Y}
    while True:
        S = {i for i, a in enumerate(A) if i not in fixed and len(a & fixed) >= 2}
        if not S:
            break
        fixed |= S
    missing = sorted(set(range(len(A)))-fixed)
    if not missing:
        return {X}, 0
    assert len(missing) == 3
    supports = []
    for i in missing:
        assert set(missing)-{i} <= A[i]
        j, = A[i] & fixed
        supports.append(rational(X[j]))
    found = set()
    for tri in frame(*supports):
        new = list(X)
        for i, v in zip(missing, tri):
            new[i] = v
        if len(set(new)) == len(A):
            assert adjacency(new) == A
            found.add(s.canonical(new))
    return found, len(missing)


def verify_systems():
    rows = {}
    graphs = {}
    for block in SYSTEMS.read_text().strip().split('\n\n'):
        title, *lines = block.splitlines()
        key, *stats = title.split()
        X = []
        for row in lines:
            v = list(map(int, row.split()))
            assert len(v) == 6
            X.append(tuple(zip(v[::2], v[1::2])))
        X = tuple(X)
        assert s.canonical(X) == X and len(X) == len(set(X))
        assert description(X) == tuple(map(int, stats))
        A = adjacency(X)
        check_critical(A)
        graph = ordered_graph(A)
        found, size = placements(X, A)
        assert X in found
        graphs.setdefault(graph, set()).add(X)
        rows[X] = (key, graph, found)
        print(title, "last slots", size, "placements", len(found))
    assert len(rows) == 8 and len(graphs) == 7
    for X, (name, graph, allowed) in rows.items():
        assert graphs[graph] == allowed
        conjugate = s.canonical(tuple(tuple((a, -b) for a, b in v) for v in X))
        assert conjugate in allowed and (conjugate != X) == (len(allowed) == 2)


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ['--systems'], ['--replay']):
        raise SystemExit("use one_interior.py [--systems|--replay] with assertions")
    verify_systems()
    if sys.argv[1:] != ['--systems']:
        rows = data()
        assert serialise(analyse_all(rows)) == SYSTEMS.read_text()
        if sys.argv[1:] == ['--replay']:
            replay(rows)
