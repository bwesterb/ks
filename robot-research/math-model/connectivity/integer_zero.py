"""Twenty-one integer rays forcing a zero. Standard library only."""
from itertools import combinations
from math import gcd


R = [
    (1,1,0), (-1,1,3), (1,-1,0), (-1,-1,3), (0,0,1), (1,0,0),
    (-1,1,1), (1,-1,2), (-1,-1,1), (1,1,2), (0,-1,1), (0,1,1),
    (-2,-1,-1), (-2,1,-1), (2,0,-1), (-1,-5,-2), (1,-5,2),
    (3,-3,2), (3,3,2), (0,1,0), (-2,0,3),
]


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert all(gcd(*v) == 1 for v in R)
    assert len({min(v,tuple(-a for a in v)) for v in R}) == len(R) == 21
    V = set(range(len(R)))
    adj = [{j for j in V if sum(x*y for x,y in zip(v,R[j])) == 0} for v in R]
    assert adj[20] == {17,18,19}
    bases = [{i,j,k} for i,j,k in combinations(V,3)
             if j in adj[i] and k in adj[i]&adj[j]]
    assert len(bases) == 11
    assert set.union(*bases) == V-{20}
    assert sum(map(len,adj)) == 82

    def colourings(selected,blocked):
        choices = [t-blocked for t in bases if not t&selected]
        if not choices:
            yield selected
            return
        for i in min(choices,key=len):
            yield from colourings(selected|{i},blocked|adj[i])

    assert not list(colourings({20},adj[20]))
    possible = list(colourings(set(),{20}))
    assert len(possible) == 20
    assert set.union(*possible) == V-{20}
    assert set.intersection(*possible) == set()
    print('21 rays, 11 bases, 41 perpendicular pairs, 20 colourings')
    print('Ray 20 is the only ray with a forced value, zero.')


if __name__ == '__main__':
    main()
