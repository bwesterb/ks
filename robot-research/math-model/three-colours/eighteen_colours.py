"""Verify the geometric classification and colouring bounds of 073c."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
import sys

from sympy import QQ, ZZ, groebner, symbols
from sympy.polys.rings import ring

from seventeen import Y, bodies, extra, graph, inspect, sign
from boundary import choices, triangles, unordered

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'valuations'))
from path_polynomials import starts, norm, dot, equations


def sub(g, keep):
    return [sum(1 << j for j, y in enumerate(keep) if g[x] >> y & 1)
            for x in keep]


def embed(h, g):
    """First subgraph embedding. Edges between images may be extra."""
    images = [-1]*len(h)

    def visit(used, avail):
        if used == (1 << len(h))-1:
            return images.copy()
        i = max((i for i in range(len(h)) if not used >> i & 1),
                key=lambda i: ((h[i] & used).bit_count(), h[i].bit_count()))
        options = avail
        for j, k in enumerate(images):
            if k != -1 and h[i] >> j & 1:
                options &= g[k]
        while options:
            v = (options & -options).bit_length()-1
            options ^= 1 << v
            if g[v].bit_count() >= h[i].bit_count():
                images[i] = v
                ok = visit(used | 1 << i, avail ^ 1 << v)
                if ok:
                    return ok
                images[i] = -1
    return visit(0, (1 << len(g))-1)


def cross(a, b):
    c = tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
    q = gcd(*c)
    assert q
    return sign(tuple(x//q for x in c))


def extend(g, m):
    p = dict(zip(m, Y))
    while True:
        for i, b in enumerate(g):
            if i in p:
                continue
            nbrs = [y for j,y in p.items() if b >> j & 1]
            if len(nbrs) >= 2:
                p[i] = cross(*nbrs[:2])
                break
        else:
            break
    keep = sorted(p)
    assert len(set(p.values())) == len(p)
    assert sub(g,keep) == graph([p[w] for w in keep])
    types = sorted(tuple(sorted(map(abs, t))) for t in set(p.values())-set(Y))
    terminal = (1,1,2)
    if len(p) == 16:
        assert types == [terminal]*3
        i,j = sorted(set(range(18))-set(p))
        assert g[i] >> j & 1 and g[i] ^ (1 << j) == g[j] ^ (1 << i)
        k = g[i] ^ (1 << j)
        assert k.bit_count() == 1 and p[k.bit_length()-1] in bodies
        return 'moving pair'
    assert len(p) == 18
    if types == [terminal]*5:
        return 'five terminals'
    assert types == [terminal]*3+[(1,2,3),(1,4,5)]
    return 'three terminals and two others'


SEEDS = {6:(1,2,7,9), 59:(0,1,3,6), 71:(0,1,4,5),
         72:(0,2,3,12), 73:(0,2,3,12)}


def algebra(h, g):
    adj = [{j for j in range(len(g)) if a >> j & 1} for a in g]
    key = SEEDS[h]
    steps = next(s for k,s in starts(adj,2) if k == key)
    R,z,x,y = ring("z,x,y",ZZ)
    O,I = R.zero,R.one
    X,U = symbols('x y')

    def monomial(e):
        m = tuple(min(a[k] for a in e.monoms()) for k in range(3))
        return R.from_dict({m: ZZ(1)})

    polys = [(e//monomial(e)).as_expr()
             for e in equations(key,steps,(O,I,z,x,y))]
    # Specifying both the necessary ideal and the branch with x,y positive.
    if h == 6:
        expected = branch = [X-U, U**2+U-1]
    elif h == 59:
        expected = [8*X**2-U-3, 8*X*U-8*X+U**2+4*U-5, (U-1)*(U+1)**2]
        branch = [U-1, 2*X**2-1]
    elif h == 71:
        expected = branch = [X*U-1, 2*U**3+2*U**2-3*U-2]
    else:
        expected = [X**2+U-2, U**2-U-1]
        branch = [U-X-1, X**2+X-1]

    def basis(L):
        return groebner(L,X,U,domain=QQ)

    assert basis(polys) == basis(expected)
    ideal = basis(branch)
    a,b,u,v = key
    p = {a:(I,O,O), b:(O,I,O), u:(O,I,I), v:(I,O,I)}
    for i,j,k,_ in steps:
        p[i] = norm(p[j],p[k],x,y)
    assert len(p) == 18

    def zero(f):
        return ideal.reduce(f.as_expr())[1] == 0

    lengths = [dot(p[i],p[i],x,y) for i in range(18)]
    assert not any(map(zero,lengths))
    added = []
    for i,j in combinations(range(18),2):
        t = dot(p[i],p[j],x,y)
        assert not zero(t*t-lengths[i]*lengths[j])
        if g[i] >> j & 1:
            assert zero(t)
        elif zero(t):
            added.append((i,j))
    assert added == ([(9,17)] if h == 72 else [])
    return 'extra edge' if added else 'new rigid'


def verify_words(g, words):
    assert words and all(any(t >> j & 1 for t in triangles(g)) for j in range(18))
    rows = set(choices(g))
    assert set(words) <= rows
    limit = max(sum(z >> i & 1 for z in words) for i in range(18))
    assert 5*limit <= 2*len(words)
    if 5*limit == 2*len(words):
        bad = [m for m in combinations_with_replacement(range(18),5)
               if all(sum(z >> i & 1 for i in m) >= 2 for z in rows)]
        assert len(bad) == 1 and len(set(bad[0])) == 5
        m, = bad
        assert m in ((6,8,10,12,17), (1,10,13,15,17))
        fixed = graph(Y+extra((0,0,1,1)))
        def inherits(j):
            keep = [i for i in range(18) if i != j]
            return unordered(sub(g,keep),[keep.index(i) for i in m],
                             fixed,[0,13,14,15,16])
        assert any(inherits(j) for j in range(18) if j not in m)
    return limit,len(words)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    lines = (HERE/'colourings18.txt').read_text().splitlines()
    data = {}
    for h,line in enumerate(lines):
        a,b = line.split('|')
        g = tuple(map(int,a.split()))
        assert len(g) == 18 and g not in data
        data[g] = (h,list(map(int,b.split())))
    assert len(data) == 77
    for g,h in combinations(data,2):
        if sorted(t.bit_count() for t in g) == sorted(t.bit_count() for t in h):
            assert not unordered(g,(),h,())
    if len(sys.argv)>1:
        raw = Path(sys.argv[1]).read_text().splitlines()
        short = [s for s in raw if len(s.split()) == 17]
        assert len(short) == 11
        inspect(short)
        long = [tuple(map(int,s.split())) for s in raw if len(s.split()) == 18]
        assert len(raw) == 88 and len(long) == 77 and set(long) == set(data)

    full = graph(Y)
    faces = [i for i,t in enumerate(Y) if sum(map(abs,t)) == 2]
    a,b = next((i,j) for i,j in combinations(faces,2) if full[i] >> j & 1)
    partial = full.copy()
    partial[a] ^= 1 << b
    partial[b] ^= 1 << a
    counts, probs = Counter(), Counter()
    for g,(h,words) in data.items():
        m = embed(full,g)
        if m:
            t = extend(g,m)
        else:
            m = embed(partial,g)
            if m:
                assert not g[m[a]] >> m[b] & 1
                t = 'missing face pair'
            else:
                t = algebra(h,g)
        counts[t] += 1
        if t in ('extra edge','missing face pair'):
            assert not words
        else:
            probs[verify_words(g,words)] += 1
    print(counts)
    print(probs)
    assert counts == {'missing face pair':41, 'extra edge':1,
                      'five terminals':15, 'moving pair':7,
                      'three terminals and two others':9, 'new rigid':4}
    assert probs == {(3,8):27, (2,5):2, (5,13):3, (4,11):2, (6,17):1}


if __name__ == '__main__':
    main()
