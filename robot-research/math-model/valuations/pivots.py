"""Count exceptional pivots and frame classes in the examples of 069."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'math-model'/'base-types'))
from cubic import seeds

def read(name, d):
    if d == 3:
        return [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
    p = ROOT/'experiments'/'local-minimality'/(name+'.txt')
    base, *rows = p.read_text().splitlines()
    assert base == '2'
    a = [list(map(int, row.split())) for row in rows]
    if d == 1:
        assert all(not any(r[1::2]) for r in a)
    return [tuple(tuple(row[i:i+d]) for i in (0,2,4)) for row in a]


def dot(u, v):
    d = len(u[0])
    out = [0]*d
    for a,b in zip(u,v):
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                k,r = divmod(i+j,d)
                out[r] += (x*y)<<k
    return tuple(out)


def order(a):
    # Uniformizer t, t**d = 2. Nonzero summands have different orders mod d.
    return min((len(a)*((x & -x).bit_length()-1)+i for i,x in enumerate(a) if x),
               default=float('inf'))


def count(name, d):
    v = read(name,d)
    n = len(v)
    order_dot = [[order(dot(x,y)) for x in v] for y in v]
    nb = [{j for j,z in enumerate(r) if z == float('inf')} for r in order_dot]
    def good(i,j):
        return 2*order_dot[i][j] >= order_dot[i][i] + order_dot[j][j]
    pivots = [i for i,H in enumerate(nb) if any(not good(x,y) for x,y in combinations(H,2))]
    bases = [b for b in combinations(range(n),3)
             if all(i in nb[j] for i,j in combinations(b,2))]
    counts = Counter(sum(any(not good(i,x) for i in b) for x in range(n)) for b in bases)
    # A frame is specified by two orthogonal unit columns. Integrality
    # of their mutual 2-by-2 block implies it for the rest by the norm
    # relations, including the corner by the unit column norm.
    edges = [(i,j) for i in range(n) for j in nb[i] if i<j]
    def match(a,b):
        return all(good(x,y) for x in a for y in b)
    classes = []
    for edge in edges:
        for group in classes:
            if match(group[0],edge):
                group.append(edge)
                break
        else:
            classes.append([edge])
    assert all(match(x,y) for group in classes for x,y in combinations(group,2))
    assert set(pivots) == {i for i in range(n) if sum(any(i in e for e in group)
                                           for group in classes) >= 2}
    return n,len(bases),len(edges),len(classes),len(pivots),min(counts),max(counts)


if __name__ == '__main__':
    for d,name in enumerate(('ck31','peres33','cubic39'),1):
        print(name,*count(name,d))
