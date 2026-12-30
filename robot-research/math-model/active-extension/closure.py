"""Finite tests for 030b, using the exact arithmetic of 028."""
import json
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'active-rays'))
from example import ORDER, SOURCE, STATE, ZERO, dot, edges, normal, nonzero, verify

v = STATE
rays = json.loads(SOURCE.read_text())['rays']


def add(w):
    """Intern a line by exact proportionality, ignoring representative sign."""
    assert nonzero(w)
    for i, u in enumerate(rays):
        if not nonzero(normal(u, w)):
            return i
    rays.append(w)
    return len(rays)-1


def perp(i,j):
    return dot(rays[i], rays[j]) == ZERO


def complete(i,j):
    return add(normal(rays[i], rays[j]))


def close():
    # Close under completion of edges and adjoining both horizontal
    # directions determined by each active ray.
    sizes = []
    active = set(ORDER[:15])
    while True:
        sizes.append(len(active))
        old = sorted(active)
        for i,j in combinations(old,2):
            if perp(i,j):
                w = normal(rays[i], rays[j])
                if dot(w,rays[v]) != ZERO:
                    active.add(add(w))
        for i in old:
            active.add(add(normal(normal(rays[i], rays[v]), rays[i])))
        if len(active) == len(old):
            break
    assert sizes == [15,23,25,26]
    H = set()
    for i in sorted(active):
        h = complete(i,v)
        H.update((h,complete(h,v)))
    assert len(H) == 26 and set(ORDER[15:19]) <= H
    assert active | H | {v} == set(range(53))
    assert all(not perp(i,v) for i in active)
    assert all(perp(i,v) for i in H)
    for i,j in combinations(range(53),2):
        if perp(i,j):
            assert complete(i,j) < 53
    return active, H


def colourings():
    graph = edges(rays)
    triples = [{i,j,k} for i in range(len(rays)) for j in graph[i] if j<i
               for k in graph[i] & graph[j] if k<j]
    assert set.union(*triples) == set(range(len(rays)))

    def visit(chosen,blocked):
        choices = [t-blocked for t in triples if chosen.isdisjoint(t)]
        if not choices:
            yield chosen
            return
        for i in min(choices,key=len):
            yield from visit(chosen | {i},blocked | graph[i])

    return list(visit(set(),{v}))


def check():
    verify()
    active, H = close()
    R = active | H
    cs = colourings()
    assert len(cs) == 848
    full = (1 << len(cs))-1
    on = {i:sum(1 << k for k,c in enumerate(cs) if i in c) for i in R}
    assert all(0 < on[i] < full for i in R)

    # Every active ray outside the closure with at least two neighbours
    # in R is in B. Two horizontal neighbours would determine v.
    B = set()
    for i,j in combinations(sorted(R),2):
        if i in H and j in H:
            continue
        x = complete(i,j)
        if x not in R and x != v and not perp(x,v):
            B.add(x)
    assert len(B) == 692
    allow = {}
    incident = {i:[] for i in R}
    for x in sorted(B):
        allow[x] = full
        for i in R:
            if perp(x,i):
                allow[x] &= ~on[i]
                incident[i].append(x)
        assert allow[x]

    # A path with two old outer labels i,j. Its two internal vertices
    # x,y are linked and neither may be perpendicular to the opposite label.
    # No assumption on the middle label is needed for this check.
    for i,j in combinations(sorted(R),2):
        bad_x = [x for x in incident[i] if not perp(x,j) and not allow[x]&on[j]]
        bad_y = [y for y in incident[j] if not perp(y,i) and not allow[y]&on[i]]
        assert all(not perp(x,y) for x in bad_x for y in bad_y)

    # Two disjoint edges with both endpoints in B and old third labels.
    pairs = [(i,x,y) for i in R for x,y in combinations(incident[i],2)
             if perp(x,y)]
    assert len(pairs) == 27
    for (i,x,y),(j,z,w) in combinations(pairs,2):
        assert (on[i]&on[j] or on[i]&(allow[z]|allow[w])
                or on[j]&(allow[x]|allow[y]))
    print('closure 26 active, 26 horizontal, 1 state')
    print('848 colourings, 692 possible new rays with two old neighbours')
    print('All path and disjoint-edge tests passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
