"""057zzb. Exact active projection Gram matrices.

No coordinates or enumeration logs are needed for the listed patterns.
With arguments, compare against the order-17 enumeration of 030c.
"""
from itertools import combinations, combinations_with_replacement as cwr
from math import gcd, lcm
import os
from pathlib import Path
import subprocess
import sys
import tempfile


# Each entry gives the number of active rays, number of pairs spanning Y
# (01,23,...), the active triples and extra perpendicularities.
PATTERNS = {
    0: (16, 5,
         [(0, 2, 4), (0, 6, 10), (3, 8, 11), (5, 12, 13),
          (7, 14, 15), (9, 13, 14), (10, 11, 12)], [(1, 15)]),
    43: (17, 6,
         [(0, 2, 4), (1, 6, 12), (2, 9, 13), (3, 12, 14),
          (6, 8, 10), (7, 13, 15), (11, 14, 16)], [(5, 15), (7, 16)]),
    45: (17, 6,
         [(0, 2, 4), (1, 7, 12), (3, 12, 13), (5, 13, 15),
          (6, 8, 10), (9, 12, 14), (11, 14, 16)], [(0, 16), (6, 15)]),
    24: (17, 5,
         [(0, 2, 10), (1, 4, 11), (3, 14, 16), (5, 13, 15),
          (6, 8, 12), (7, 10, 13), (9, 11, 14), (12, 15, 16)], []),
    26: (17, 5,
         [(0, 2, 10), (1, 4, 11), (3, 15, 16), (5, 14, 16),
          (6, 10, 12), (7, 11, 13), (8, 12, 14), (9, 13, 15)], []),
    27: (17, 5,
         [(0, 2, 10), (1, 4, 11), (3, 13, 15), (5, 12, 14),
          (6, 10, 12), (7, 15, 16), (8, 11, 13), (9, 14, 16)], []),
    28: (17, 5,
         [(0, 2, 10), (1, 4, 11), (3, 14, 16), (5, 15, 16),
          (6, 10, 12), (7, 13, 15), (8, 11, 13), (9, 12, 14)], []),
    30: (17, 5,
         [(0, 2, 10), (1, 11, 13), (3, 15, 16), (4, 6, 11),
          (5, 10, 12), (7, 14, 16), (8, 12, 14), (9, 13, 15)], []),
    31: (17, 5,
         [(0, 2, 10), (1, 13, 15), (3, 14, 16), (4, 6, 11),
          (5, 10, 12), (7, 15, 16), (8, 11, 13), (9, 12, 14)], []),
    32: (17, 5,
         [(0, 2, 10), (1, 13, 15), (3, 14, 16), (4, 6, 11),
          (5, 12, 14), (7, 15, 16), (8, 10, 12), (9, 11, 13)], []),
}


def data(index):
    n, k, triples, extra = PATTERNS[index]
    pairs = [(2*i, 2*i+1) for i in range(k)]
    contexts = pairs+triples
    edges = sorted(extra + [e for t in contexts for e in combinations(t, 2)])
    assert len(set(edges)) == len(edges)
    return n, contexts, edges


def check_minimal(index):
    n, contexts, edges = data(index)

    def visit(chosen, skip):
        blocked = {skip}
        for a,b in edges:
            if a in chosen:
                blocked.add(b)
            if b in chosen:
                blocked.add(a)
        for t in contexts:
            if skip not in t and chosen.isdisjoint(t):
                return any(visit(chosen | {x}, skip) for x in t if x not in blocked)
        return True

    assert not visit(set(), -1)
    assert all(visit(set(), i) for i in range(n))


# Rows and polynomials are sparse integer dictionaries. A monomial
# is the sorted tuple of variable indices, with repetition.
def add(a, b, m=1, y=1):
    """m a + y b, updating a in place when m=1."""
    if m != 1:
        a = {v:x*m for v,x in a.items()}
    for k,c in b.items():
        d = a.get(k, 0) + y*c
        if d:
            a[k] = d
        elif k in a:
            del a[k]
    return a


def mul(a,b):
    v = {}
    for k,c in a.items():
        for h,x in b.items():
            w = tuple(sorted(k+h))
            v[w] = v.get(w, 0) + c*x
    return {k:x for k,x in v.items() if x}


def primitive(a):
    if not a:
        return a
    g = gcd(*a.values()) * (-1 if a[max(a)] < 0 else 1)
    return {v:c//g for v,c in a.items()}


def subtract(a,b,key):
    p,q = a[key],b[key]
    h = gcd(p,q)
    return primitive(add(a,b,q//h,-p//h))


def gauss(seq):
    base = {}
    for row in seq:
        v = primitive(row.copy())
        while v:
            k = max(v)
            if k not in base:
                break
            v = subtract(v,base[k],k)
        if v:
            base[k] = v
    s = sorted(base)
    for i,k in enumerate(s):
        for h in s[i+1:]:
            if k in base[h]:
                base[h] = subtract(base[h],base[k],k)
    return base


def kernel(rows, variables):
    variables = list(variables)
    dct = gauss(rows)
    free = {x:i for i,x in enumerate(v for v in variables if v not in dct)}
    D = lcm(*(r[k] for k,r in dct.items()))
    coords = {}
    for v in variables:
        if v in free:
            coords[v] = {free[v]: D}
        else:
            coords[v] = {free[k]: -x*(D//dct[v][v])
                         for k,x in dct[v].items() if k != v}
    return len(free), coords


def gram(n, contexts, edges):
    """Return parameter count, reduced matrix and full Gram entry function.
    Use index -1 for Y, and shift all indices up by one in the first kernel.
    """
    rows = [{0:-1, **{x+1:1 for x in t}} for t in contexts]
    d,U = kernel(rows,range(n+1))

    def element(i,j):
        return mul({(x,):c for x,c in U[i+1].items()},
                   {(x,):c for x,c in U[j+1].items()})

    linear = [add(element(i,i),element(-1,i),1,-1) for i in range(n)]
    linear.extend(element(i,j) for i,j in edges)
    r,V = kernel(linear,cwr(range(d),2))

    def entry(u,v):
        return {(i,):c for i,c in V[min(u,v),max(u,v)].items()}

    G = [[entry(i,j) for j in range(d)] for i in range(d)]

    def dot(i,j):
        v = {}
        for (u,w),k in element(i,j).items():
            add(v,entry(u,w),1,k)
        return v

    return r,G,dot


def minors(G):
    def det(x,y):
        if not x:
            return {():1}
        v = {}
        for j,c in enumerate(y):
            term = mul(G[x[0]][c],det(x[1:],y[:j]+y[j+1:]))
            add(v,term,1,1-2*(j%2))
        return v

    for x,y in cwr(combinations(range(len(G)),4),2):
        yield det(x,y)


def verify(index):
    check_minimal(index)
    r,G,dot = gram(*data(index))
    assert len(G) == 5
    assert r == (2 if index in (43,45) else 3)
    pivots = gauss(minors(G))
    scale = dot(-1,-1)
    print(index, 'parameters', r, 'Y squared', scale, 'minor rank', len(pivots))
    if not scale:
        assert index in (24,27,30)
        return
    assert list(scale) == [(0,)] and scale[0,] > 0
    z,x,b,y = (0,0,0,0), (0,0,0,1), (0,0,1,1), (0,0,0,2)
    if index == 0:
        assert dot(0,0) == {(1,):scale[0,]}
        assert pivots[y] == {y:5,x:-3,z:-3}
        assert pivots[b] == {b:107,x:4,z:-3}
    elif index == 43:
        assert dot(0,0) == {(1,):scale[0,]}
        assert pivots[b] == {b:11,x:-2,z:-1}
    elif index == 45:
        assert pivots[x] == {x:55,z:-1}
    else:
        assert index in (26,28,31,32)
        assert pivots[z] == {z:1}
    return dot


def compare(paths):
    """Only for the application to the labels and counts of 030c."""
    from eleven_active import sixteen, eighteen

    def graph(index):
        n, k, triples, extra = PATTERNS[index]
        g = [0]*n
        for i,j in data(index)[2]:
            sixteen.join(g,i,j)
        return sixteen.augment(g,k)

    assert graph(0) == sixteen.target()
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', '-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp', '-o', exe], check=True)
        rows = eighteen.order17(exe,paths)
        compare_rows(rows, graph, exe)


def compare_rows(rows, graph, exe):
    from eleven_active import seventeen

    for i in PATTERNS:
        if i:
            assert graph(i) == rows[i-1]
    bare = []
    tests = left = immediate = 0
    for i,q in enumerate(rows,1):
        st = seventeen.Extension(q,exe)
        extra = {(x,y) for x,y in combinations(range(17),2)
                 if q[x] >> y & 1 and not q[x] & q[y]}
        if not extra:
            bare.append(i)
            continue
        candidates = {t:st.query(t) for t in extra if st.matched.isdisjoint(t)}
        known = extra-candidates.keys()
        if any(set(t).isdisjoint(u) for t,u in combinations(known,2)):
            immediate += 1
        possible = st.test(candidates,1)
        tests += len(candidates)
        left += len(possible)
        assert any(set(t).isdisjoint(u) for t,u in combinations(extra-possible,2))
    assert bare == [24,26,27,28,30,31,32]
    assert (tests,left,immediate) == (13,4,49)
    print('All listed labels match 030 and 030c. No other bare graph.')
    print('Two disjoint spare edges in each of the other 50 patterns.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for index in PATTERNS:
        verify(index)
    if sys.argv[1:]:
        compare(sys.argv[1:])
