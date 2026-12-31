"""057zzaz. Exact boundary checks and geometry for a subdivided prism."""
from collections import Counter
from itertools import combinations
from math import gcd
from binary_pair import check, cross, product


# Graph on bases. Eliminate all patterns except the displayed prism.
B = [(0,4,5), (1,6,7), (2,10,13), (3,11,15),
     (4,6,16), (5,8,9), (7,8,12), (9,10,11), (12,13,14), (14,15,16)]


def patterns(t, b):
    # Terminal vertices 0 through b-1 need two edges, others three.
    g = [set() for _ in range(t)]

    def visit():
        room = [3-(i < b)-len(g[i]) for i in range(t)]
        i = next((i for i in range(t) if room[i]), None)
        if i is None:
            yield [set(u) for u in g]
            return
        far = {i}
        for _ in range(3):
            far |= set().union(*(g[j] for j in far))

        def fill(start):
            if not room[i]:
                yield from visit()
                return
            used_empty = False
            for j in range(start,t):
                if not room[j] or j in far or (i < b and j < b):
                    continue
                if any(k in g[j] or g[k] & g[j] for k in g[i]):
                    continue
                if j >= b and not g[j]:
                    if used_empty:
                        continue
                    used_empty = True
                g[i].add(j)
                g[j].add(i)
                room[i] -= 1
                yield from fill(j+1)
                room[i] += 1
                g[i].remove(j)
                g[j].remove(i)
        yield from fill(i+1)
    yield from visit()


def equivalent(g):
    h = [{j for j, t in enumerate(B) if i!=j and set(t)&set(s)}
         for i, s in enumerate(B)]
    if len(g) != len(h):
        return False

    def assign(f):
        i = len(f)
        if i == len(g):
            return True
        return any(assign(f+[j]) for j in range(len(h)) if j not in f
                   and len(g[i]) == len(h[j])
                   and all((k in g[i]) == (f[k] in h[j]) for k in range(i)))
    return assign([])


def enumerate_graphs():
    for t,b in ((5,3),(7,3),(9,3),(6,4),(8,4),(10,4)):
        counts = Counter()
        for g in patterns(t,b):
            if equivalent(g):
                counts['prism'] += 1
                continue
            slots = [{i} for i in range(b)]
            slots += [{i,j} for i in range(t) for j in g[i] if i<j]
            graph = [{j for j,w in enumerate(slots) if i!=j and v&w}
                     for i,v in enumerate(slots)]
            bases = [tuple(i for i,v in enumerate(slots) if j in v)
                     for j in range(t)]
            assert all(len(s)==3 for s in bases)
            counts[check(graph, bases)] += 1
        print(t,b,counts)


# Univariate integer polynomials as dictionaries exponent -> coefficient.
def add(*polys):
    t = Counter()
    for p in polys:
        t.update(p)
    return {i:x for i,x in t.items() if x}


def mul(p, q):
    out = Counter()
    for i,x in p.items():
        for j,y in q.items():
            out[i+j] += x*y
    return add(out)


def power(p, k):
    out = {0:1}
    for _ in range(k):
        out = mul(out,p)
    return out


def primitive(p):
    if not p:
        return p
    h = gcd(*p.values())
    if p[max(p)] < 0:
        h = -h
    return {i:x//h for i,x in p.items()}


def divmod_poly(p,q):
    # Division up to nonzero rational scale.
    assert q
    a = max(q)
    r = {}
    while p and max(p) >= a:
        b = max(p)
        r = add(mul(r,{0:q[a]}), {b-a:p[b]})
        p = add(mul(p,{0:q[a]}), mul(q,{b-a:-p[b]}))
    return primitive(r), primitive(p)


def common(polys):
    p = {}
    for q in polys:
        while q:
            p,q = q,divmod_poly(p,q)[1]
    return primitive(p)


def reduce_ab(p):
    if not p:
        return {}
    assert len({(i%2,j%2) for i,j in p}) == 1
    d = max(i//2 for i,j in p)
    U, V = {1:1,2:1}, {0:1,1:-1,2:-1}
    return add(*(mul({j//2:w},mul(power(U,i//2),power(V,d-i//2)))
                 for (i,j),w in p.items()))


def dot(u,v):
    return add(*(product(p,q) for p,q in zip(u,v)))


def regular(p):
    assert p
    for f in ({1:1}, {1:1,0:1}, {1:1,0:2}, {1:2,0:3},
              {3:1,2:1,1:-2,0:-1}, {2:2,1:4,0:1}, {3:1,2:2,1:1,0:1}):
        while max(p) >= max(f):
            q,r = divmod_poly(p,f)
            if r:
                break
            p = q
    assert max(p) == 0, p


def prism():
    one, a, b = {(0,0):1}, {(1,0):1}, {(0,1):1}
    v = {0:(one,{},{}),4:({},one,{}),5:({},{},one),
         6:(one,{},a),8:(one,b,{})}
    for i,j,k in ((16,4,6),(9,5,8),(7,6,8),(12,7,8),(1,6,7),
                  (14,12,16),(13,12,14),(15,14,16),(10,9,13),
                  (11,9,10),(2,10,13),(3,11,15)):
        v[i] = cross(v[j],v[k])
    expected = {(1,0):-1}
    for f in ({(0,0):1,(0,2):1}, {(2,2):1,(2,0):1,(0,2):1},
              {(2,4):1,(2,2):1,(2,0):-1,(0,4):1,(0,2):1}):
        expected = product(expected,f)
    assert dot(v[11],v[15]) == add(expected)
    P = {3:1,2:3,1:2,0:-1}
    pairs = {p for t in B for p in combinations(t,2)}
    for i,j in combinations(range(17),2):
        regular(common(map(reduce_ab, cross(v[i],v[j]))))
        d = reduce_ab(dot(v[i],v[j]))
        if (i,j) in pairs:
            assert not d
        elif (i,j) == (0,3):
            q,r = divmod_poly(d,P)
            assert not r
            regular(q)
        else:
            regular(d)
    print('prism verified')
    return v, P


def choices(bases, terminals, extra=()):
    pairs = {p for t in bases for p in combinations(t,2)} | set(extra)

    def visit(selected):
        t = next((t for t in bases if not selected.intersection(t)), None)
        if t is None:
            yield ''.join('1' if i in selected else '0' for i in terminals)
        else:
            for i in t:
                if all(tuple(sorted((i,j))) not in pairs for j in selected):
                    yield from visit(selected | {i})

    return Counter(visit(set()))


def extend(v,P):
    v[17] = cross(v[0],v[3])
    bases = B + [(0,3,17)]
    pairs = {p for t in bases for p in combinations(t,2)}
    for i,j in combinations(range(18),2):
        assert any(divmod_poly(reduce_ab(p),P)[1] for p in cross(v[i],v[j]))
        p = reduce_ab(dot(v[i],v[j]))
        assert (not divmod_poly(p,P)[1]) == ((i,j) in pairs)
    for i,j in combinations((1,2,17),2):
        d = dot(v[i],v[j])
        lhs = product(d,d)
        for _ in range(6):
            lhs = product(lhs,{(0,0):1,(0,2):1})
        rhs = product(dot(v[i],v[i]),dot(v[j],v[j]))
        equation = add(lhs,{k:-4*w for k,w in rhs.items()})
        assert not divmod_poly(reduce_ab(equation),P)[1]
    result = choices(bases,(1,2,17))
    assert result == {w: 3 for w in ('100','010','001','111')}
    print('extension verified',result)


if __name__ == '__main__':
    assert __debug__
    enumerate_graphs()
    extend(*prism())
    print('generic',choices(B,range(4)))
    print('exceptional',choices(B,range(4),[(0,3)]))
