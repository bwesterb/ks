"""Two winding tests with X at zero. Uses 051m's exact assignment routine."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'connectivity'))
import quadrant_cycles as qc


def prices(rays, graph, bases, x):
    horizontal = graph[x]
    active = set(range(len(rays))) - horizontal - {x}
    quadrant = qc.quadrants(rays, active, rays[x])
    group, ids, uses = {}, {}, {}
    for i in sorted(active):
        hs = graph[i] & horizontal
        if hs:
            h, = hs
            uses[i] = h
            j = min(hs | (graph[h] & horizontal))
        else:
            uses[i] = None
            j = i
        group[i] = ids.setdefault(j, len(ids))

    occurrences = Counter()
    choices = {(h, i): set() for h in horizontal for i in range(4)}
    for b in bases:
        if x in b:
            continue
        if all(i in active for i in b):
            occurrences.update(b)
        else:
            h, = (i for i in b if i in horizontal)
            for i in b:
                if i != h:
                    choices[h, quadrant[i]].add(i)
    t = sum(occurrences.values())//3

    # 056at. Vertices store quadrant, horizontal, A set and weight.
    vs = [(quadrant[i], uses[i], {i} | choices.get((uses[i], quadrant[i]), set()), w)
          for i, w in occurrences.items()]
    for h, k in combinations(sorted(horizontal), 2):
        if k not in graph[h]:
            continue
        if all(any(choices[a, i] for i in range(4)) for a in (h, k)):
            for i in range(4):
                z, = [j for j in (h, k) if choices[j, i]]
                vs.append((i, z, choices[z, i], 1))

    def adjacent(u, v):
        _, h, a, _ = u
        _, k, b, _ = v
        return (h is not None and k in graph[h]) or any(graph[i] & b for i in a)

    new = qc.minimum_price([v[3] for v in vs],
          ((i, j, int(u[0] > v[0])) for i, u in enumerate(vs)
           for j, v in enumerate(vs) if adjacent(u, v)))
    new -= (len(vs)-len(occurrences))//4

    # 051n. All groups contribute four slots.
    slots = {i: 4*group[i]+quadrant[i] for i in active}
    weights = [1]*(4*len(ids))
    for i, w in occurrences.items():
        weights[slots[i]] += w
    edges = [(i, j) for i in range(len(weights))
             for j in range(len(weights)) if i//4 == j//4 and i != j]
    edges.extend((slots[i], slots[j]) for i in active for j in active & graph[i])
    old = qc.minimum_price(weights, ((i, j, int(i % 4 > j % 4)) for i, j in edges)) - len(ids)
    assert old <= new <= t
    return t, old, new


def induced(name, delete):
    rays, g = qc.read(name+'.txt')
    ids = [i for i in range(len(rays)) if i not in delete]
    rays = [rays[i] for i in ids]
    graph = [{j for j, k in enumerate(ids) if k in g[i]} for i in ids]
    bs = [(x,y,z) for x in range(len(rays)) for y in graph[x] if x<y
          for z in graph[x] & graph[y] if y<z]
    return rays, graph, bs, ids


def example(name, delete, pole):
    rays, g, bases, ids = induced(name, delete)
    t, old, new = prices(rays, g, bases, ids.index(pole))
    print(name, delete, pole, t, old, new)
    assert old == t-1 and new == t


if __name__ == '__main__':
    example('ck31', (1,), 30)
    example('peres33', (1,), 3)
