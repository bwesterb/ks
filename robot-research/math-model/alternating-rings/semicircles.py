"""Verify the four-ray test on every single-failure selection of 102a."""
from collections import Counter
from itertools import combinations
from rings import essential, qc


def selections(graph, bases):
    if not bases:
        yield ()
        return
    for v in min(bases, key=len):
        for rest in selections(graph, [b-graph[v] for b in bases if v not in b]):
            yield (v,) + rest


def semicircle(rays, selected):
    if len(selected) < 3:
        return True
    normals = [qc.normal(rays[i], rays[j]) for i, j in combinations(selected, 2)]
    signs = [[qc.sign(qc.dot(rays[x], u)) for x in selected] for u in normals]
    if not any(map(any, signs)):
        return True
    for i, j in combinations(range(len(normals)), 2):
        s = qc.sign(qc.dot(normals[i], normals[j]))
        if s and all(s*a*b <= 0 for a, b in zip(signs[i], signs[j])):
            return True
    return False


def check(name):
    rays, g = qc.read(name+'.txt')
    n = len(g)
    bases = [{x, y, z} for x in range(n) for y in g[x] if x < y
             for z in g[x] & g[y] if y < z]
    necessary, extra = essential(g, bases)
    for kind, choices in [('basis', necessary), ('extra', extra)]:
        counts = Counter()
        for key in choices:
            graph, rows = g, bases
            if kind == 'basis':
                rows = bases[:key]+bases[key+1:]
            else:
                i, j = key
                graph = [set(a) for a in g]
                graph[i].remove(j)
                graph[j].remove(i)
            options = list(selections(graph, rows))
            assert len({frozenset(s) for s in options}) == len(options)
            hits = sum(semicircle(rays, s) for s in options)
            assert hits > 0
            counts[len(options), hits] += 1
        print(name, kind, sorted(counts.items()))
        print('all, pass', sum(a*t for (a, b), t in counts.items()),
              sum(b*t for (a, b), t in counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    for s in ('ck31', 'peres33'):
        check(s)
