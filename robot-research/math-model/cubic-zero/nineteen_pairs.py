"""091s. Sharp nineteen-pair construction at seven horizontal centres."""

from fractions import Fraction as F
from itertools import combinations

from seven_stars import I, dot, scale, sqrt


t, u = F(10, 9), F(9, 2)
S = I(F(40913302, 10**8), F(40913303, 10**8))


def parameters(s):
    r = ((1+s*t)*(1+t*u)*sqrt(u*u-1) /
         ((1+s*s)*(1+t*t)*(1+u*u)))
    d = sqrt(1+1/(r*r))
    f = r*r*r*r*(1+t*d)*(1+u*d)-(1+t*u)
    return r, d, f


def check():
    assert parameters(S.lo)[2].hi < 0 < parameters(S.hi)[2].lo
    r, d, _ = parameters(S)
    assert t < d.lo <= d.hi < u
    W = [(1, S), (1, t), (1, u), (1, -u), (1, -t), (1, -S), (1, 0)]
    roots = [(1/r, 0), (-r, -r*d), (-r, r*d)]
    rays = {'X': (0, 0, 1)}
    edges = set()
    triples = set()

    def edge(a, b):
        edges.add(frozenset((a, b)))

    def frame(*r):
        triples.add(frozenset(r))
        for a, b in combinations(r, 2):
            edge(a, b)

    for j, (a, b) in enumerate(W):
        rays[f'H{j}'] = (-b, a, 0)
        edge('X', f'H{j}')
    frame('R0', 'R1', 'R2')
    edge('R0', 'H6')
    for i, labels in enumerate(((0, 1, 2, 3, 4, 5),
                                (2, 3, 4, 5, 6, 0, 1),
                                (4, 5, 6, 0, 1, 2, 3))):
        v = roots[i]
        prev = f'R{i}'
        rays[prev] = (*v, 1)
        for j in labels:
            w = W[j]
            v = scale(w, dot(v, w)/dot(w, w))
            mate = scale(v, -1/dot(v, v))
            if (i, j) == (2, 6):
                # The equality of this pair follows by reflection and
                # reversing the other path, not by interval arithmetic.
                left, right = 'M16', 'L16'
            else:
                left, right = f'L{i}{j}', f'M{i}{j}'
                rays[left] = (*v, 1)
                rays[right] = (*mate, 1)
            frame(f'H{j}', left, right)
            edge(prev, right)
            prev = left
        edge(prev, f'R{i}')

    for a, b in combinations(rays, 2):
        test = dot(rays[a], rays[b])
        if frozenset((a, b)) not in edges:
            assert test.hi < -F(1, 200) or test.lo > F(1, 200)
        else:
            assert test.lo <= 0 <= test.hi
    adj = {a: frozenset(b for b in rays if frozenset((a, b)) in edges)
           for a in rays}
    assert len(set(adj.values())) == len(rays)
    assert {frozenset((a, b, c)) for a, b, c in combinations(rays, 3)
            if a in adj[b] and b in adj[c] and c in adj[a]} == triples
    assert (len(rays), len(edges), len(triples)) == (49, 91, 20)
    print('rays', len(rays), 'pairs', len(edges), 'bases', len(triples))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
