"""056bp3. Count possible directions for the two mates of a wing.
Run with argument 2, choosing the cubic configuration of 057h.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'frame-cliques'))
from near_exact import CASE, old, dot, cross
assert CASE == 2

def contacts(v):
    return {i for i,y in enumerate(old) if not dot(v,y)}

poles = {cross(x,y) for x,y in combinations(old,2)} - set(old)
hits = {v:contacts(v) for v in poles}
print(len(poles),Counter(map(len,hits.values())))
assert Counter(map(len,hits.values())) == {2:81,3:2}
large = [h for h in hits.values() if len(h)==3]
assert large[0] & large[1]

counts = Counter()
for v,w in combinations(poles,2):
    if dot(v,w) or (hits[v]&hits[w]):
        continue
    u = cross(v,w)
    others = [x for x in poles - {v,w} if not dot(x,u)]
    counts[len(others)] += 1
    for x in others:
        assert not contacts(cross(x,u))
print(counts)
