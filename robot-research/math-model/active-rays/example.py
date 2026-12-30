"""Exact check of the upper example, graph identification and extension.

Labels 0,...,19 come from experiments/minimal/set20.json. A scalar is a
coefficient list in the basis 1,t,t^2,t^3 where t = sqrt(sqrt(2)-1).
"""
import json
from itertools import combinations
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[2] / 'experiments/minimal/set20.json'
ZERO = (0,0,0,0)
STATE = 19
# Entries 0..14 are active, then four completion labels, then the state.
ORDER = (9,12,6,0,14,7,17,1,13,5,11,3,16,4,2,10,15,18,8,19)


def multiply(a,b):
    # Polynomial reduction by t^4 + 2t^2 - 1.
    z = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    for k in (6,5,4):
        z[k-4] += z[k]
        z[k-2] -= 2*z[k]
    return z[:4]


def dot(u,v):
    return tuple(map(sum, zip(*(multiply(a,b) for a,b in zip(u,v)))))


def normal(u,v):
    def coordinate(i,j):
        return tuple(x-y for x,y in zip(multiply(u[i],v[j]), multiply(u[j],v[i])))
    return [coordinate(1,2),coordinate(2,0),coordinate(0,1)]


def nonzero(u):
    return any(tuple(x) != ZERO for x in u)


def edges(rays):
    assert all(map(nonzero,rays))
    adj = [set() for _ in rays]
    for i,j in combinations(range(len(rays)),2):
        assert nonzero(normal(rays[i],rays[j]))
        if dot(rays[i],rays[j]) == ZERO:
            adj[i].add(j)
            adj[j].add(i)
    return adj


def verify():
    rays = json.loads(SOURCE.read_text())['rays']
    assert len(rays) == 20
    adj = edges(rays)
    assert adj[STATE] == {8,10,15,18}
    assert sorted(ORDER) == list(range(20))
    assert set(ORDER[15:19]) == adj[STATE] and ORDER[19] == STATE
    # Complete triples avoiding the state, with their zero outcomes removed.
    contexts = []
    for i,j,k in combinations(range(STATE),3):
        if j in adj[i] and k in adj[i] & adj[j]:
            contexts.append({i,j,k} - adj[STATE])
    pairs = [c for c in contexts if len(c) == 2]
    triples = [c for c in contexts if len(c) == 3]
    assert len(pairs) == 4 and len(triples) == 7 and len(contexts) == 11
    active = set(ORDER[:15])
    assert set.union(*contexts) == active
    assert {frozenset(c) for c in pairs} == {
        frozenset(x) for x in [(3,7),(5,9),(6,13),(14,16)]}
    extra = {frozenset((i,j)) for i,j in combinations(active,2) if j in adj[i]
             and not any(i in c and j in c for c in contexts)}
    assert extra == {frozenset((3,17))}
    # All choices of a subset of active vertices, independent of check.cpp.
    omitted = set()
    for mask in range(1 << len(active)):
        chosen = {v for i,v in enumerate(ORDER[:15]) if mask >> i & 1}
        if any(adj[v] & chosen for v in chosen):
            continue
        missed = [j for j,c in enumerate(contexts) if c.isdisjoint(chosen)]
        assert missed
        if len(missed) == 1:
            omitted.add(missed[0])
    assert len(omitted) == 11

    # Extension with the state assigned zero. Select all four original
    # horizontals, and hit every active triple by the following four ones.
    ones = {1,4,11,17}
    selected = ones | adj[STATE]
    assert all(adj[i].isdisjoint(selected) for i in selected)
    assert all(len(c & ones) == 1 for c in triples)
    # The only horizontal rays forced to zero by the four active ones.
    blocked = [normal(rays[i],rays[STATE]) for i in ones]
    assert all(map(nonzero,blocked))
    assert all(dot(x,y) != ZERO for x,y in combinations(blocked,2))
    assert all(nonzero(normal(x,rays[j])) for x in blocked for j in adj[STATE])
    assert all(dot(rays[i],rays[j]) != ZERO for i,j in combinations(adj[STATE],2))
    # These are the labelled masks of the unique survivor of the geng run.
    return [sum(1 << i for i,v in enumerate(ORDER) if v in adj[w]) for w in ORDER]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print('survivor 15 7 4', *verify())
