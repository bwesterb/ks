"""At most one forbidden horizontal 00 on at most 17 active rays.

Supply the five order-17 logs of 030c or a single combined log.
"""
from collections import Counter
from itertools import combinations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import smaller_components as sc
ROOT = sc.ROOT
sys.path.insert(0,str(ROOT/'prescribed'))
import horizontal
import closure as cl
import seventeen as s
import sixteen


def fifteen():
    A,H = cl.close()
    R = A | H
    cs = cl.colourings()
    assert len(cs) == 848
    full = (1 << len(cs))-1
    on = {i:sum(1 << k for k,c in enumerate(cs) if i in c) for i in R}
    assert all(0 < on[i] < full for i in R)
    hh = [(i,j) for i,j in combinations(H,2) if not cl.perp(i,j)]
    assert all(full & ~on[i] & ~on[j] for i,j in hh)
    assert all(full & ~on[i] & ~on[j] for i in A for j in H)
    D = set(cl.ORDER[15:19])
    assert len({frozenset(c & D) for c in cs}) == 13

    outside = {cl.complete(i,j) for i,j in combinations(sorted(R),2)
               if i in A or j in A}
    outside = {x for x in outside - R - {cl.v} if not cl.perp(x,cl.v)}
    assert len(outside) == 692
    allow = {}
    incident = {i:[] for i in R}
    for x in sorted(outside):
        allow[x] = full
        for i in R:
            if cl.perp(x,i):
                allow[x] &= ~on[i]
                incident[i].append(x)
        assert allow[x]

    old = new = 0
    for i in R:
        # One endpoint in the finite list, the other with just i as old neighbour.
        for y in incident[i]:
            assert sum(not ((on[i] | allow[y]) & ~on[j]) for j in H) <= 1

        # Both endpoints in the list, completing an old i.
        for x,y in combinations(incident[i],2):
            if not cl.perp(x,y):
                continue
            old += 1
            keep = on[i] | allow[x] | allow[y]
            assert sum(not (keep & ~on[j] & ~on[k]) for j,k in hh) <= 1
            for z in (x,y):
                assert all((on[i] | allow[z]) & ~on[j] for j in H)
    assert old == 27
    for x,y in combinations(sorted(outside),2):
        if not cl.perp(x,y):
            continue
        w = cl.normal(cl.rays[x],cl.rays[y])
        if cl.dot(w,cl.rays[cl.v]) != cl.ZERO:
            continue
        if any(not cl.nonzero(cl.normal(w,cl.rays[i])) for i in H):
            continue
        new += 1
        assert sum(not ((allow[x] | allow[y]) & ~on[j]) for j in H) <= 1
    print('15 active', old, 'old completions,', new, 'new horizontal ones', flush=True)


def relations(c, n, depth):
    """Equality (0) or orthogonality (1) of normals, active edge (2)."""
    rep = {i:i for i in range(n)}
    for x,y in c.known:
        rep[y] = x
    tests = {}
    for x,y in combinations(sorted(set(rep.values())),2):
        tests[0,x,y] = c.query((x,),y)
        tests[1,x,y] = c.query((x,),(y,))
    for x,y in combinations(range(n),2):
        if not s.adjacent(c.g,x,y):
            tests[2,x,y] = c.query(x,y)
    return rep, c.test(tests,depth)


def classes(rep, left):
    """Assign the normals to horizontal directions and their mates."""
    labels = sorted(set(rep.values()))
    current = {}

    def visit(i):
        if i == len(labels):
            yield {j:current[x] for j,x in rep.items()}
            return
        x = labels[i]
        for y in labels[:i]+[x]:
            if y != x and current[y][0] != y:
                continue
            for b in range(1+int(y != x)):
                if all((a^b,u,x) in left for u,(v,a) in current.items() if y == v):
                    current[x] = y,b
                    yield from visit(i+1)
                    del current[x]
    yield from visit(0)


def misses(options, C, edges):
    """Count impossible prescriptions on two different horizontal axes."""
    labels = sorted({v for v,a in C.values()})
    paired = [(x,y) for x,y in edges if C[x] == C[y]]
    good = []
    for S in options:
        if any(i in S and j in S for i,j in edges):
            continue
        need = {C[x] for x in S} | {
            (C[x][0], 1-C[x][1]) for x,y in paired if not S & {x,y}}
        if len({v for v,a in need}) == len(need):
            good.append(need)
    return sum(all((x,a^1) in U or (y,b^1) in U for U in good)
               for x,y in combinations(labels,2) for a,b in product(range(2),repeat=2))


def augmented(g, C, extra):
    """Require the classified horizontal incidences and selected active edges."""
    v = len(C)
    q = [row & ((1 << v)-1) for row in g[:v]] + [0]
    H = {}
    for x,h in C.items():
        if h not in H:
            H[h] = len(q)
            q.append(0)
            sixteen.join(q,v,H[h])
        sixteen.join(q,x,H[h])
    for h in H:
        y,a = h
        if not a and (y,1) in H:
            sixteen.join(q,H[h],H[y,1])
    for x,y in extra:
        sixteen.join(q,x,y)
    return q


def certify(c, n, options, depth):
    rep,left = relations(c,n,depth)
    if len(left) > 12:
        return None
    forced = [(x,y) for x,y in combinations(range(n),2) if s.adjacent(c.g,x,y)]
    optional = [(x,y) for t,x,y in sorted(left) if t == 2]
    queries = []
    count = worst = 0

    def rejects(x,y,C):
        return C[x][0] == C[y][0] and (
            C[x] != C[y] or any({x,y} <= set(t) for t in c.triples)
            or ((x in c.matched or y in c.matched) and (x,y) not in c.known))

    for C in classes(rep,left):
        if any(rejects(x,y,C) for x,y in forced):
            continue
        extra = [(x,y) for x,y in optional if not rejects(x,y,C)]
        count += 1
        total = misses(options,C,forced+extra)
        if total <= 1:
            worst = max(worst,total)
            continue
        # Testing all optional edges together suffices unless the overestimate
        # fails. In the latter case try each actual subset separately.
        if len(extra) > 6:
            return None
        for r in range(len(extra)+1):
            for subset in combinations(extra,r):
                q = misses(options,C,forced+list(subset))
                if q <= 1:
                    worst = max(worst,q)
                    continue
                aug = augmented(c.g,C,subset)
                if len(aug) > 31:
                    return None
                queries.append(aug)
                if len(queries) > 100:
                    return None
    if sixteen.survivors(c.exe,queries,depth):
        return None
    return count, len(queries), worst


def check_graphs(exe, graphs):
    depths = Counter()
    total = checks = 0
    worst = Counter()
    for i,g in enumerate(graphs):
        n = 16 if not i else 17
        c = s.Extension(g,exe)
        options = horizontal.choices(c,range(n))
        for d in (1,5,12,34):
            result = certify(c,n,options,d)
            if result is not None:
                count,q,m = result
                if n == 16:
                    assert m == 0
                total += count
                checks += q
                depths[d] += 1
                worst[m] += 1
                print('case',i,'depth',d,'classes',count,'checks',q,'bound',m, flush=True)
                break
        else:
            raise RuntimeError(f'unresolved {g}')
    print('depths',sorted(depths.items()),'classes',total,'checks',checks,'worst',worst)


def old_examples():
    old = list(s.old_extensions())
    simple = [row & ~(1<<16) for row in old[0]]
    simple[16] = 0
    return [simple]+old


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    fifteen()
    counts,graphs = s.read(sys.argv[1:])
    assert counts == [776579,1477789357,133530797,28323801,16765]
    representatives = {}
    for g in graphs:
        representatives.setdefault(s.relabel(g),g)
    assert len(representatives) == 1386
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        ROOT/'active-extension'/'filter.cpp','-o',exe],check=True)
        left = sixteen.survivors(exe,list(representatives.values()),34)
        assert len(left) == 57
        check_graphs(exe,old_examples()+left)


if __name__ == '__main__':
    main()
