"""105c. Verify the small graph counts and the six-basis obstruction."""
from collections import defaultdict
from itertools import combinations

import through_eleven as s
import first_irrational as f
from dense import small

BAD = 'abc ade cjk dgh fgi jlm bf el hk im'.split()


def placed(v):
    assert all(any(s.cross(a,b)) for a,b in combinations(v,2))
    return tuple(sum(1 << j for j,b in enumerate(v) if not s.dot(a,b)) for a in v)


def witnesses(v, table):
    """Add up to two rays of degree exactly two to B."""
    g = placed(v)
    n = len(g)
    assert s.edges(g) == 2*n-4
    table[n].add(s.canon(g))
    if n == 12:
        return
    for i,j in combinations(range(n),2):
        if g[i] & g[j]:
            continue
        w = s.cross(v[i], v[j])
        if sum(s.dot(a,w) == 0 for a in v) == 2:
            witnesses(v + [w], table)


def check_obstruction():
    g = s.graph(BAD)
    assert s.edges(g) == 22 and min(map(int.bit_count,g)) == 3
    assert all((u & v).bit_count() <= 1 for u,v in combinations(g,2))
    assert s.signs(g)
    A,B = f.A,f.B
    P = dict(f=(0,1,1), b=(1,0,0), a=(0,1,0), d=(1,0,1))
    for x,y,z in 'cab ead gdf hdg ifg kch jck lej mij'.split():
        assert x not in P
        cross = s.cross(f.scaled(P[y]), f.scaled(P[z]))
        # Constants in the starting quadruple may be Python integers.
        P[x] = f.primitive(tuple(f.R(q) for q in cross))
    assert set(P) == set('abcdefghijklm')
    for x,y in f.constraints(BAD):
        h = f.inner(P[x], P[y])
        if (x,y) == ('l','m'):
            assert h in (A**3*B, -A**3*B)
        else:
            assert h == 0
    print('six bases verified')


def check():
    table = defaultdict(set)
    t = 2
    witnesses([(1,0,0),(1,t,0),(1,0,t),(-t,0,1),(-t,1,0),
               (1,t,t),(t,-1,-1),(0,1,-1),(0,1,0),(0,0,1)], table)
    assert [len(table[n]) for n in (10,11,12)] == [1,4,23]
    for line in (f.HERE/'twelve.txt').read_text().splitlines():
        _,*words = line.split()
        g = placed([tuple(map(int,w.split(','))) for w in words])
        if s.edges(g) >= 20:
            table[12].add(s.canon(g))
    by_size = small()
    for n,m,total,yes in [(10,16,2,1), (11,18,11,4), (12,20,82,30), (12,21,3,1)]:
        row = [g for g in by_size[n] if s.edges(g) == m]
        good = {s.canon(g) for g in row if s.signs(g)}
        assert len(row) == total and len(good) == yes
        assert good == {g for g in table[n] if s.edges(g) == m}
        print('pairs', n,m,total,yes)
    check_obstruction()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    check()
