"""096c. A weighted independent set on the rays shared by bases."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'fields'))
from half_angles import record, triangles


def minimum(graph, bases):
    multiplicity = Counter(x for b in bases for x in b)
    rays = sorted((x for x in graph if multiplicity[x] >= 2),
                  key=multiplicity.get, reverse=True)
    weight = [multiplicity[x]-1 for x in rays]
    neighbours = [sum(1 << j for j, y in enumerate(rays) if y in graph[x])
                  for x in rays]

    @lru_cache(maxsize=None)
    def maximum(mask):
        if not mask:
            return 0, ()
        bit = mask & -mask
        i = bit.bit_length()-1
        skip = maximum(mask ^ bit)
        value, selected = maximum((mask ^ bit) & ~neighbours[i])
        return max(skip, (weight[i]+value, (rays[i],)+selected))

    best, choices = maximum((1 << len(rays))-1)
    assert all(not graph[x].intersection(choices) for x in choices)
    missed = sum(not set(b).intersection(choices) for b in bases)
    assert len(choices)+missed == len(bases)-best
    return len(bases)-best, choices


if __name__ == '__main__':
    data = HERE.parents[1] / 'experiments' / 'interval-test'
    for name in ('real', 'eleven', 'built', 'cap-passes', 'order28-linear', 'angle-passes'):
        counts = Counter()
        for i, line in enumerate((data / (name+'.g6')).read_text().splitlines()):
            graph = record(line)
            bases = triangles(graph)
            value, selected = minimum(graph, bases)
            counts[value] += 1
            if name == 'real' and i == 0:
                assert len(graph) == 31 and len(bases) == 17 and value == 10
        print(name, sum(counts.values()), sorted(counts.items()))
