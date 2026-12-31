"""Compare the circulation bounds of 051m and 051n at exact poles."""
from collections import Counter
import quadrant_cycles as qc


def compare(rays, graph, bases, pole, vertex=None):
    horizontal = set() if vertex is None else graph[vertex]
    active = set(range(len(rays))) - horizontal - {vertex}
    colours = qc.quadrants(rays, active, pole)
    edges = []
    if vertex is None:
        slots = {i: i for i in active}
        phases = [colours[i] for i in range(len(rays))]
        weights = [0]*len(rays)
        groups = 0
    else:
        ids = {}
        slots = {}
        for i in sorted(active):
            hs = graph[i] & horizontal
            if hs:
                h, = hs
                j = min(hs | (graph[h] & horizontal))
            else:
                j = i
            slots[i] = 4*ids.setdefault(j, len(ids)) + colours[i]
        groups = len(ids)
        phases = [0,1,2,3]*groups
        weights = [1]*len(phases)
        for k in range(0,len(phases),4):
            edges.extend((i,j) for i in range(k,k+4) for j in range(k,k+4) if i != j)
    t = 0
    for b in bases:
        if all(i in active for i in b):
            t += 1
            for i in b:
                weights[slots[i]] += 1
    edges.extend((slots[i], slots[j]) for i in active for j in graph[i] & active)
    assert all(phases[i] != phases[j] for i,j in edges)
    winding = qc.minimum_price(weights, ((i,j,int(phases[i]>phases[j])) for i,j in edges))
    bound = 4*winding - sum(weights)
    assert sum(weights) == 4*groups + 3*t
    t0, _, old = qc.evaluate(rays, graph, bases, pole, vertex)
    assert t == t0 and old <= bound <= t-4
    return t, old, bound


def check(name):
    rays, g = qc.read(name+'.txt')
    bs = [(x,y,z) for x in range(len(rays)) for y in g[x] if x<y
          for z in g[x] & g[y] if y<z]
    actual = Counter(compare(rays,g,bs,p,x) for x,p in enumerate(rays))
    generic = Counter(compare(rays,g,bs,p) for p in qc.chambers(rays))
    print(name, len(bs), flush=True)
    for label, hist in [('actual', actual), ('generic', generic)]:
        print(label, sorted(hist.items()), flush=True)
        assert all(t-4 == new for t,old,new in hist)
        print('improved', sum(c for (t,old,new), c in hist.items() if old<new), 'of', hist.total())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for system in ('ck31', 'peres33'):
        check(system)
