"""047g. Three extra interior rays over Conway--Kochen or Peres,
or two over the 13 interiors of Integer 34. Use SymPy and assertions.
"""
from collections import Counter
from contextlib import redirect_stdout
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import sympy as sp

import completion
import eleven_sides as sides
import recover13 as q
from two_extras import interior, options

HERE = Path(__file__).resolve().parent
t = sp.symbols('t')


def ray(x):
    """Ordinary integers here, unlike the codes in completion.example."""
    return q.normal(tuple((v,0) for v in x))


def vec(x):
    assert all(not b for a,b in x)
    return sp.Matrix([a for a,b in x])


def candidates(rays):
    old = q.complete(rays)
    return {z for x,y in combinations(old,2)
            if (z:=q.cross(x,y)) not in old and interior(z)}


def representatives(R,U):
    def tr(v):
        return q.normal((v[a],tuple(k*i for k in v[b]),tuple(k*j for k in v[c])))
    images = {x:set() for x in U}
    for a,b,c in permutations(range(3)):
        for i,j in product((1,-1),repeat=2):
            if {tr(v) for v in R} != R:
                continue
            for x in U:
                images[x].add(tr(x))
    return sorted(x for x in U if min(images[x]) == x)


class Colourings:
    def __init__(self,vertices):
        V = sorted(vertices)
        bit = {x:1<<i for i,x in enumerate(V)}
        g = {bit[x]:sum(bit[y] for y in V if q.perpendicular(x,y)) for x in V}
        self.bit, self.g = bit, g
        self.bases = tuple(i|j|k for i,j,k in combinations(g,3) if g[i]&j and g[i]&g[j]&k)

        @lru_cache(None)
        def visit(todo,off):
            if not todo:
                return True
            options = min((b & ~off for b in todo),key=int.bit_count)
            while options:
                v = options & -options
                if visit(tuple(b for b in todo if not b&v), off|g[v]):
                    return True
                options -= v
            return False
        self.visit = visit

    def colour(self,p,one=None,zero=None):
        hit = 0 if one is None else self.bit[one]
        off = 0 if zero is None else self.bit[zero]
        if hit & (off|self.bit[p]):
            return False
        todo = tuple(b for b in self.bases if not b & (hit|self.bit[p]))
        return self.visit(todo,off | self.g.get(hit,0))

    def forced(self,p,one=None):
        if not self.colour(p,one):
            return None
        return {v for v in self.bit if not self.colour(p,one,v)}


def real_factors(poly):
    """Every real root of a nonzero polynomial of degree at most two."""
    assert not poly.is_zero and poly.degree() <= 2
    for g,_ in poly.factor_list()[1]:
        if g.degree() == 1 or g.discriminant() >= 0:
            yield g


def zero(expr,g):
    # g irreducible over Q, so vanishing is independent of root choice.
    return sp.Poly(expr,t,domain=sp.QQ).rem(g).is_zero


def outside(w,Q,g):
    return not any(all(zero(c,g) for c in w.cross(vec(v))) for v in Q)


def low_contacts(R):
    O = q.complete(R)
    states = Colourings(O)
    marked = pairs = 0
    for p in sorted(O-R):
        F = states.forced(p)
        assert F is not None and len(F) <= 1
        if not F:
            continue
        marked += 1
        M, = F
        assert M in R
        # A basis with an old ray M and two new ones can be met at M.
        assert not F & q.AXES
        conditional = {a:states.forced(p,a) for a in q.AXES}
        ab = [a for a in q.AXES if conditional[a] is not None]
        assert len(ab)==2 and p not in q.AXES
        a,b = sorted(ab)
        U,V = conditional[a],conditional[b]
        assert sorted((len(U),len(V)))==[9,11]
        m,n,r = vec(M)
        # All interior x perpendicular to M after setting the second
        # coordinate to one. The two sides have labels a and b.
        x = sp.Matrix([-(n+r*t)/m,1,t])
        y,z = [x.cross(x.cross(vec(d))) for d in (a,b)]
        for u,v in product(U,V):
            pairs += 1
            g = sp.gcd(sp.Poly(y.dot(vec(u)),t,domain=sp.QQ),
                       sp.Poly(z.dot(vec(v)),t,domain=sp.QQ))
            for f in real_factors(g):
                assert any(zero(c,f) for c in x)
    return marked,pairs


def exceptional_pair(Q,P):
    """New side with both new interiors having just one contact in Q."""
    states = Colourings(Q)
    triggers = 0
    checks = Counter()
    seen = set()
    for p in sorted(P):
        F = states.forced(p)
        assert F is not None
        if not F & q.AXES or len(F) < 3:
            continue
        triggers += 1
        if frozenset(F) in seen:
            continue
        seen.add(frozenset(F))
        a, = F & q.AXES
        h = sp.Matrix([0,1,t] if vec(a)[0] else [1,0,t] if vec(a)[1] else [1,t,0])
        for i,j in combinations(sorted(F-{a}),2):
            u,v = vec(i),vec(j)
            r = sp.Poly(h.dot(u)*h.dot(v)-u.dot(v)*h.dot(h),t,domain=sp.QQ)
            for f in real_factors(r):
                if zero(t,f) or not outside(h,Q,f):
                    continue
                y,z = u.cross(h),v.cross(h)
                if any(zero(c,f) for c in (*y,*z)):
                    continue
                counts = [sum(zero(w.dot(vec(d)),f) for d in Q) for w in (y,z)]
                assert max(counts)>=2
                checks[tuple(sorted(counts))] += 1
    return triggers,checks


def extensions(R,three):
    O = q.complete(R)
    P = O-R
    if three:
        U = candidates(R)
        reps = representatives(R,U)
        print('Two contacts and representatives',len(U),len(reps))
        starts = [R|{x} for x in reps]
    else:
        starts = [R]
    enlarged = set()
    marked = 0
    roots = Counter()
    for H in starts:
        Q = q.complete(H)
        n,c = exceptional_pair(Q,P)
        marked += n
        roots.update(c)
        with redirect_stdout(None):
            tail = options(Q)
        for k in tail:
            assert len(k)==2 and all(interior(x) and x not in Q for x in k)
            enlarged.add(H|k)
    print('Forced triples, exceptional roots, finite sets',marked,roots,len(enlarged))
    assert (marked,roots)=={
        31:(2,Counter({(2,3):1})), 33:(0,Counter()), 34:(6,Counter({(2,3):3}))
    }[len(O)]
    return enlarged

def summary(vertices):
    edges = [(x,y) for x,y in combinations(vertices,2) if q.perpendicular(x,y)]
    bases = sum(sum(q.perpendicular(x,z) and q.perpendicular(y,z) for z in vertices)
                for x,y in edges)
    assert bases%3 == 0
    sides = sum(interior(x) and interior(y) and not interior(q.cross(x,y)) for x,y in edges)
    return (len(vertices),len(edges),bases//3,sides)


def classify(R,pool):
    O = q.complete(R)
    P = O-R
    bad = 0
    counts = Counter()
    seen = {}
    for H in sorted(pool,key=sorted):
        assert len(H)==15 and R < H
        check = Colourings(q.complete(H))
        if all(check.colour(p) for p in P):
            continue
        bad += 1
        for planes,essential in sides.minimal_planes(H):
            if P <= planes:
                continue
            counts[len(planes),essential] += 1
            if essential:
                V = H|planes
                seen[sides.canonical(V)] = summary(V)
    print('After one deletion, minimal plane sets',bad,counts)
    print('Critical',sorted(seen.values()))
    return seen


def edited(O,add,remove):
    delta = {ray(x) for x in add}
    missing = {ray(y) for y in remove}
    assert missing <= O and O.isdisjoint(delta)
    return (O-missing)|delta


def control(V,index):
    """Graph comparison with the archived corpus, independent of coordinates."""
    import lzma
    from importlib.util import module_from_spec, spec_from_file_location
    spec = spec_from_file_location('flat',HERE.parent/'flat-data/check.py')
    flat = module_from_spec(spec)
    spec.loader.exec_module(flat)
    vertices = sorted(V)
    g = tuple(sum(1<<j for j,y in enumerate(vertices) if q.perpendicular(x,y)) for x in vertices)
    with lzma.open(HERE.parent/'valuations/real46.g6.xz') as f:
        line = next(s for i,s in enumerate(f,1) if i==index)
    n = line[0]-63
    assert n==len(g)
    h = [0]*n
    k = 0
    for i in range(n):
        for j in range(i):
            if (line[1+k//6]-63) >> (5-k%6) & 1:
                h[i] |= 1<<j
                h[j] |= 1<<i
            k += 1
    assert flat.canon(g)==flat.canon(tuple(h))


def verify():
    for name in ('ck31','peres33','i34'):
        initial = q.INTERIOR34 if name=='i34' else completion.example(name)
        R = frozenset(q.decode(v) for v in initial if all(v))
        O = q.complete(R)
        assert len(O) == {'ck31':31,'peres33':33,'i34':34}[name]
        three = len(R)==12
        if three:
            assert low_contacts(R)==((8,792) if name=='ck31' else (0,0))
        pool = extensions(R,three)
        assert len(pool)==dict(ck31=8790,peres33=4006,i34=249)[name]
        seen = classify(R,pool)
        if name=='ck31':
            short = edited(O,[(1,-2,-3),(1,5,-3),(2,1,-1),(3,0,1)],[(0,1,2),(0,2,-1)])
            long = {ray(tuple(map(int,z.split())))
                    for z in (HERE/'eleven_side_35.txt').read_text().splitlines()}
            control(short,78)
            control(long,103)
            assert seen == {sides.canonical(short):(33,76,18,10),
                            sides.canonical(long):(35,80,20,11)}
        elif name=='i34':
            other = edited(O,[(1,3,2),(1,3,-5),(3,-1,0)],[(0,2,1),(0,1,-2)])
            control(other,113)
            assert seen == {sides.canonical(other):(35,82,19,10)}
        else:
            assert not seen


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    verify()
