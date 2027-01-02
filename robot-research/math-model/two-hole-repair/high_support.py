"""107zf. The two positive contact graphs and the projection test."""
from itertools import combinations
import project_pair as project

A = (274, 131137, 16648, 84, 73737, 67648, 6186, 10496, 34949, 134144,
     18944, 2016, 57408, 20624, 13316, 200960, 163888, 98818)
B = (1030, 49, 147521, 73808, 266, 34882, 2092, 84224, 2192, 142336,
     2561, 2016, 57344, 21000, 12420, 200736, 163976, 98820)
STEPS_A = [(11,5,9), (15,16,17), (6,5,11), (8,11,15), (10,9,11),
           (7,8,11), (1,6,17), (12,6,15), (0,1,8), (13,7,12),
           (14,10,12), (4,0,16), (3,4,6), (2,8,14)]
STEPS_B = [(11,7,9), (15,16,17), (5,11,15), (8,7,11), (10,9,11),
           (6,5,11), (2,6,17), (3,6,16), (13,3,9), (14,2,7),
           (0,2,10), (4,3,8), (12,13,15), (1,4,5)]
Z = (0, 0)
ZERO = (Z, Z, Z)


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+2*b*d, a*d+b*c


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def cases():
    for graph, u, steps, a, b in [(A, 5, STEPS_A, (1,0), (1,1)),
                                  (B, 7, STEPS_B, (2,0), (2,0))]:
        def dual(x):
            return mul(a, x[0]), mul(b, x[1]), x[2]

        def dot(x, y):
            r,s,t = (mul(v, w) for v,w in zip(dual(x), y))
            return add(r, add(s,t))

        def normal(x, y):
            p, q = dual(x), dual(y)
            return tuple(sub(mul(p[i-2], q[i-1]), mul(p[i-1], q[i-2]))
                         for i in range(3))

        vec = project.golden.vector
        V = [None]*18
        V[16], V[17], V[u], V[9] = vec(1,0,0), vec(0,1,0), vec(0,1,1), vec(1,0,1)
        used = [(16,17), (u,16), (9,17)]
        for w,x,y in steps:
            assert V[w] is None and graph[w] >> x & graph[w] >> y & 1
            used.extend([(w,x), (w,y)])
            V[w] = normal(V[x], V[y])
        used.extend([(2,3), (4,13), (13,14)] if graph == A else [(0,1), (12,14), (13,14)])
        assert {tuple(sorted(e)) for e in used} == {
            (i,j) for i,j in combinations(range(18), 2) if graph[i] >> j & 1}
        assert all(normal(x, y) != ZERO for x,y in combinations(V, 2))
        exact = tuple(sum(1 << j for j,y in enumerate(V) if dot(x,y) == Z) for x in V)
        assert all(not g & ~e for g,e in zip(graph, exact))
        triples = [(i,j,k) for i,j,k in combinations(range(18), 3)
                   if exact[i] >> j & exact[i] >> k & exact[j] >> k & 1]
        if graph == B:
            assert [(i,j) for i,j in combinations(range(18), 2)
                    if (exact[i] ^ graph[i]) >> j & 1] == [(5,12)]
            assert len(triples) == 6 and (5,12,15) in triples
            continue
        assert exact == A and len(triples) == 5
        count = 0
        for P,S,w in project.nine_small.explore(A):
            count += 1
            assert len(P) == 3 and len(S) == 1
            assert all(t == 1 + (j in (6,8)) + 2*(j == 11) for j,t in enumerate(w))
            yield 18, V, P, S[0], normal, dot
        assert count == 8


if __name__ == '__main__':
    stats = project.check(cases())
    row = [stats[18,k] for k in ('bad', 'valid', 'x', 'y')]
    assert row == [2, 22, 192, 770]
    print('coincidences, placements, start with x, start with y', *row)
