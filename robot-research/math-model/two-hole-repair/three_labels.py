"""107zx. Small neighbour weight after deleting one of ten lists."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

import high_support
import project_pair
import project_sharp
import weight23


def examples():
    # Two stars of 090f: axes and the three golden rays have weight two.
    graph, _ = next(weight23.examples())
    yield 'stars', graph, [2]*3+[1]*10+[2]*3, None
    seen = set()
    for data in project_pair.cases(), high_support.cases(), project_sharp.cases():
        for i,V,P,s,N,dot in data:
            A = [sum(1 << j for j,y in enumerate(V) if dot(x,y) == (0,0))
                 for x in V]
            T = triples(A)
            w = Counter(x for t in T+list(P)+[(s,)] for x in t)
            k = str(i) if i != 18 or max(w.values()) == 2 else '18-high'
            if k in seen:
                continue
            seen.add(k)
            geom = (V,N,dot) if k in {'3','6'} else None
            yield k,A,[w[j] for j in range(len(V))],geom
    assert seen == {'3','6','18','18-high','19'}


def triples(A):
    return [t for t in combinations(range(len(A)),3)
            if all(A[p] >> q & 1 for p,q in combinations(t,2))]


def check(name,A,w,geom,*,allow=None):
    n = len(A)
    assert sum(w) == 22 and min(w) > 0
    tau = Counter(x for t in triples(A) for x in t)
    assert all(tau[j] <= w[j] for j in range(n))
    sat = sum(1 << j for j in range(n) if tau[j] == w[j])

    def seven(start,used,wt):
        if wt == 7:
            yield used
            return
        assert wt < 7
        for i in range(start,n):
            if not used & A[i]:
                yield from seven(i+1,used | 1 << i,wt+w[i])

    def masks(start,used,seen):
        yield used,seen
        for i in range(start,n):
            if not A[i] & seen:
                yield from masks(i+1,used | 1 << i,seen | A[i])

    C = list(seven(0,0,0))
    assert C
    N = dict(masks(0,0,0))
    if allow is not None:
        N = {m:seen for m,seen in N.items() if allow(m)}
    B = {m:sum(1 << j for j,s in enumerate(C) if s & m) for m in N}
    all_bad = (1 << len(C))-1
    heavy = [m for m in N if not m & N[m] & sat and (m & N[m]).bit_count() <= 4]
    assert all(B[m] != all_bad for m in heavy)
    light = [m for m in heavy if (m & N[m]).bit_count() <= 2]
    free = [m for m in light if not m & N[m]]

    # Three unpaired labels. Some old seven must fit at least two.
    for x,y,z in combinations_with_replacement(light,3):
        if x & y or z & (x | y):
            continue
        assert (B[x] & B[y] | B[z] & (B[x] | B[y])) != all_bad

    # Paired y,z. The third label x must be taken with one of y,z.
    extra = 0
    for x in light:
        for y,z in combinations_with_replacement(free,2):
            if x & (y | z) or y & z or y & N[z]:
                continue
            if (B[x] | B[y] & B[z]) != all_bad:
                continue
            V,normal,dot = geom
            a,b,c = (v for j,v in enumerate(V) if x >> j & 1)
            assert dot(normal(a,b),c) != (0,0)
            extra += 1
    print(name,len(C),len(heavy),len(light),len(free),extra)
    return len(C),len(heavy),len(light),len(free),extra


if __name__ == '__main__':
    for inputs in examples():
        check(*inputs)
