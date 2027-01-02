"""107zw. Extra rays at the two weighted exceptions of 073e."""
from itertools import combinations_with_replacement

from weight23 import examples


def check_triples(masks):
    # Specialize y^3=2, z^2=(1+y)^2+1 in the table of 073e.
    y,z,p = 26,11,29
    h = y+1
    assert (y**3-2)%p == (z**2-h**2-1)%p == 0
    V = [
        (0,0,1), (1,1,z), (y*y-z,-h*z,y*h*z), (1,-1,y), (1,0,h),
        (1,0,0), (1,-h-z,y), (y*y+z,h*z,y*h*z), (1,h,0), (1,1,-y),
        (0,1,0), (1,-h+z,-y), (z,-z,-y*y), (0,1,1), (0,1,-1),
        (1,-1,-y), (-1,h,0), (1,0,-h), (1,1,y)
    ]
    for m in masks:
        if m.bit_count() <= 2:
            continue
        u,v,w = (t for i,t in enumerate(V) if m & (1 << i))
        val = sum(u[i]*(v[i-2]*w[i-1]-v[i-1]*w[i-2]) for i in range(3))
        assert val % p


def check(graph,w):
    n = len(graph)

    def six(start,used,wt):
        if wt == 6:
            yield used
            return
        assert wt < 6
        for i in range(start,n):
            if not used & graph[i]:
                yield from six(i+1,used | 1 << i,wt+w[i])

    def choices(start,used,seen):
        yield used
        for i in range(start,n):
            if not graph[i] & (used | seen):
                yield from choices(i+1,used | 1 << i,seen | graph[i])

    C = list(six(0,0,0))
    raw = list(choices(0,0,0))
    if n == 19:
        check_triples(raw)
    else:
        assert max(m.bit_count() for m in raw) == 2
    masks = [m for m in raw if m.bit_count() <= 2]
    bad = {m:sum(1 << j for j,s in enumerate(C) if s & m) for m in masks}
    pairs = [(m | t,bad[m] & bad[t]) for m,t in combinations_with_replacement(masks,2)
             if not m & t]

    best = 0
    for m,b in bad.items():
        # A six fails if blocked by m or blocked by both members
        # of one of two pairs. Count only new failures per pair.
        rest = [(u & ~b,t) for t,u in pairs if not t & m]
        rest.sort(key=lambda t: -t[0].bit_count())
        for i,(v,x) in enumerate(rest):
            if b.bit_count()+2*v.bit_count() <= best:
                break
            for z,t in rest[i:]:
                if b.bit_count()+v.bit_count()+z.bit_count() <= best:
                    break
                if not x & t:
                    best = max(best, (b | v | z).bit_count())
    print(n,len(C),len(raw),len(masks),len(pairs),len(C)-best)
    assert best < len(C)


if __name__ == '__main__':
    for args in examples():
        check(*args)
