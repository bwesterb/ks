"""Verify the additional classification of the E rows of 054d."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from three_separation import bits, selections


def graph(n,blocks):
    adj = [0]*n
    for block in blocks:
        for i,j in combinations(block,2):
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    return adj


START = [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(5,9),(7,10)]
FORBID = graph(14,START+[(7,10,11),(6,12,13),(12,4),(12,8),(11,13)])
TEN = graph(17,START+[(5,9,11),(7,10,12),(6,13,14),(8,13,15),
                      (12,14,16),(15,11),(16,4)])
EIGHT = graph(17,START+[(4,11,12),(5,13,14),(6,15,16),
                        (11,6),(12,7),(13,4),(14,8),(15,3),(16,8)])


def contains(g,h):
    # Injection of the vertices of h into g, preserving every edge.
    def visit(todo,possible):
        if not todo:
            return True
        i = min(bits(todo),key=lambda j:possible[j].bit_count())
        rest = todo^(1<<i)
        for j in bits(possible[i]):
            t = possible.copy()
            for u in bits(rest):
                t[u] &= ~(1<<j)
                if (h[i]>>u)&1:
                    t[u] &= g[j]
                if not t[u]:
                    break
            else:
                if visit(rest,t):
                    return True
        return False

    places = [sum(1<<j for j,v in enumerate(g) if v.bit_count()>=w.bit_count()) for w in h]
    return visit((1<<len(h))-1,places)


def rows(path):
    counts = Counter()
    for line in path.read_text().splitlines():
        if line[0]!='E':
            continue
        i,j,_,_,*g = map(int,line.split()[1:])
        n = len(g)
        T = sum((g[i]&g[j]).bit_count() for i in range(n) for j in bits(g[i]))//6
        if contains(g,FORBID):
            case = 'forbidden'
        elif n==17 and T==6:
            case = 'six'
        elif g==TEN:
            case = 'ten'
        else:
            assert g==EIGHT and (i,j) in ((7,1),(8,0))
            case = 'eight'
        counts[n,T,case] += 1
    print(sorted(counts.items()))
    assert counts=={(16,9,'forbidden'):1,(17,10,'forbidden'):5,(17,10,'ten'):1,
                    (17,6,'six'):32,(17,8,'eight'):2}


def example():
    v = [(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,-1,1),(1,0,1),(-1,0,1),
         (1,2,0),(-2,1,0),(1,1,-1),(-2,1,-1),(-1,-1,-1),(2,-1,-1),
         (1,-1,-1),(1,2,-1),(-1,1,-1),(-1,-2,-1)]

    def dot(i,j):
        return sum(a*b for a,b in zip(v[i],v[j]))

    for i,j in combinations(range(17),2):
        assert dot(i,j)**2 < dot(i,i)*dot(j,j)
    g = [sum(1<<j for j in range(17) if not dot(i,j)) for i in range(17)]
    assert g==EIGHT
    sets = list(selections(g,0))
    pairs = set()
    for i,j in combinations(range(17),2):
        vals = {((r>>i)&1,(r>>j)&1) for r in sets}
        if vals=={(0,0),(1,1)}:
            assert 5*dot(i,j)**2 == 4*dot(i,i)*dot(j,j)
            pairs.add((i,j))
    print(len(sets),sorted(pairs))
    assert pairs=={(0,8),(1,7)}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rows(Path(sys.argv[1]))
    example()
