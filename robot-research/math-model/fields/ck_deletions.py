"""049k. Edge and vertex deletions in the Conway-Kochen graph."""
from collections import Counter
from itertools import combinations

from half_angles import ROOT, full, log_halves, record, reflections, starts


def ck():
    path = ROOT/'experiments/local-minimality/ck31.txt'
    degree, *rows = path.read_text().splitlines()
    assert degree == '2'
    a = [list(map(int, row.split())) for row in rows]
    assert all(v[1::2] == [0]*3 for v in a)
    v = [x[::2] for x in a]
    g = {i: {j for j, y in enumerate(v) if not sum(a*b for a, b in zip(x, y))}
         for i, x in enumerate(v)}
    assert len(g) == 31 and sum(map(len, g.values())) == 142
    assert g == record((ROOT/'experiments/interval-test/real.g6').read_text().splitlines()[0])
    return g


def test(g):
    if any(len(n) < 2 for n in g.values()):
        return 'degree'
    if any(len(g[i]) == len(g[j]) == 2 for i in g for j in g[i]):
        return 'chain'
    for name, method in [('reflection', reflections), ('products', log_halves)]:
        if any(full(g, s) for s in starts(g, method(g))):
            return name
    return 'remaining'


def run():
    graph = ck()
    edges = [(i, j) for i in graph for j in graph[i] if j > i]
    for mode in ('vertices', 'edges'):
        for d in (1, 2):
            c = Counter()
            remaining = []
            for deleted in combinations(graph if mode == 'vertices' else edges, d):
                if mode == 'vertices':
                    g = {v: n-set(deleted) for v, n in graph.items() if v not in deleted}
                else:
                    g = {v: n.copy() for v, n in graph.items()}
                    for i, j in deleted:
                        g[i].remove(j)
                        g[j].remove(i)
                t = test(g)
                c[t] += 1
                if t == 'remaining':
                    remaining.append(deleted)
                    assert full(g, (2, 4, 9, 10, 11, 14, 16, 19, 20, 21))
            print(mode, d, sorted(c.items()))
            if remaining:
                print(remaining)
            assert remaining == ([(0, 3), (0, 15), (3, 15)]
                                 if mode == 'vertices' and d == 2 else [])


if __name__ == '__main__':
    run()
