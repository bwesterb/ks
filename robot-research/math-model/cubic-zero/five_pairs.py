"""091h. Two completions of one nine-context list, using integers in Z[sqrt(3)]."""
from collections import Counter
from itertools import combinations

from seventeen_zero import add, mul


def vectors(second):
    # Rays are projective. Use four times the diagonal metric of 091e.
    D = ((4,0),(2,0),(-1,1))
    n = 18 if second else 17
    X = n+5
    R = [None]*(X+1)
    for i,v in [(0,(1,0,0)),(2,(0,1,0)),(10,(0,0,1)),(1,(0,1,1)),
                (3,(1,0,1)),(X,(1,1,1))]:
        R[i] = tuple((q,0) for q in v)
    R[5] = ((1,0),(1,1),(0,0))
    R[8] = ((1,0),(0,0),(3,1))

    def normal(u,v):
        a,b = [list(map(mul,D,h)) for h in (u,v)]
        return tuple(add(mul(a[p-2],b[p-1]),mul((-1,0),mul(a[p-1],b[p-2])))
                     for p in range(3))

    def dot(u,v):
        a,b,c = map(mul,D,map(mul,u,v))
        return add(a,add(b,c))

    def nonzero(u):
        return any(z != (0,0) for z in u)

    for i,j,k in [(n,0,1),(n+1,2,3),(4,1,5),(n+2,4,5),(6,1,8),(n+3,6,X),
                  (7,6,n+3),(n+4,8,X),(9,8,n+4),(11,1,4),(12,5,10),(13,3,7),
                  (14,3,13)]:
        R[i] = normal(R[j],R[k])
    if second:
        R[15]=((1,-1),(-10,4),(4,0))
        R[16]=normal(R[5],R[15])
        R[17]=normal(R[15],R[16])
    else:
        R[15]=normal(R[5],R[13])
        R[16]=normal(R[13],R[15])
    edges = set()
    for i,j in combinations(range(X+1),2):
        assert nonzero(normal(R[i],R[j]))
        if dot(R[i],R[j]) == (0,0):
            edges.add((i,j))
    triples = [b for b in combinations(range(X+1),3)
               if all(e in edges for e in combinations(b,2))]
    H = [normal(R[i],R[X]) for i in range(n)]
    same = [(i,j) for i,j in combinations(range(n),2) if not nonzero(normal(H[i],H[j]))]
    perp = [(i,j) for i,j in combinations(range(n),2) if dot(H[i],H[j]) == (0,0)]
    standard = {(2*i,2*i+1) for i in range(5)}
    more = set() if second else {(0,15),(1,15),(11,16)}
    assert set(same)==standard|more and not perp
    return edges,triples


def selections(edges,bases,chosen=frozenset()):
    for b in bases:
        if chosen.isdisjoint(b):
            for i in b:
                if all((min(i,j),max(i,j)) not in edges for j in chosen):
                    yield from selections(edges,bases,chosen | {i})
            return
    yield chosen


def check(second):
    edges,triples = vectors(second)
    n = 18 if second else 17
    core = [(0,2,10),(1,4,11),(3,13,14),(5,10,12)]
    core += [(2*i,2*i+1,n+i) for i in range(5)]
    ten = core + [(15,16,17) if second else (13,15,16)]
    eleven = ten + [(4,9,14)]
    extra = [(1,6),(2,8),(4,9),(6,8),(7,12),(7,13),(9,14)]
    extra += [(i,n+5) for i in range(n,n+5)]
    extra += [(3,15),(5,16),(11,17)] if second else [(5,15),(11,16)]
    bare = {e for b in ten for e in combinations(b,2)} | set(extra)
    added = {(4,14)} if second else {(4,14),(15,17)}
    assert sorted(triples) == sorted(eleven) and edges == bare | added

    def word(s):
        return sum(1 << (i-n) for i in s if i>=n)

    small = [{0,3,5,6,9,11},{0,3,5,7,9,11}]
    larger = small + [{0,3,5,7,8,11}]
    for name,e,T,m,missing,count in [
            ('retained',bare,ten,198 if second else 121,{0},108),
            ('listed',edges,ten,168 if second else 81,{0,3},98),
            ('geometric',edges,eleven,120 if second else 53,
             {0,3,20} if second else {0,3,20,21,23,29,31},64)]:
        words = Counter(map(word,selections(e,T)))
        print(n,name,sum(words.values()),sorted(set(range(32))-words.keys()))
        assert sum(words.values()) == m and set(range(32))-words.keys() == missing
        assert [b for b in T if all(map(word,selections(e,[c for c in T if c!=b])))] == T[10:]
        assignments = list(selections(e,core+T[10:]))
        masks = Counter(map(word,assignments))
        assert len(assignments) == count
        assert set(range(32))-masks.keys() == missing.intersection({3,20})
        want = small if T==eleven else larger
        assert {s for s in assignments if not word(s)} == set(map(frozenset,want))
    if not second:
        # Removing 14 removes two bases. Require X at one.
        T = [t for t in eleven if 14 not in t]
        choices = [s for s in selections(edges,T) if not word(s)]
        assert choices == [{1,2,5,7,9,16}]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check(False)
    check(True)
