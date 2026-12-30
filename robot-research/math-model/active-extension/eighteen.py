"""Extend the context enumeration and geometric tests of 030c to order 18."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

import seventeen
import sixteen
from seventeen import adjacent

HERE = Path(__file__).resolve().parent
A = 18
ACTIVE = range(A)


def representatives(exe, paths):
    """Use one full labelling per refinement key. Add no incidence assumptions."""
    counts, graphs = seventeen.read(paths, A)
    unique = {}
    for g in graphs:
        unique.setdefault(seventeen.relabel(g,A),g)
    print('order 18 grouped inputs',len(unique),flush=True)
    left = sixteen.survivors(exe,list(unique.values()),34)
    print('order 18 survivors',len(left),sorted(Counter(len(g)-A-1 for g in left).items()))
    return left


def order17(exe, paths):
    counts, graphs = seventeen.read(paths)
    assert counts == [776579,1477789357,133530797,28323801,16765]
    unique = {}
    for g in graphs:
        unique.setdefault(seventeen.relabel(g),g)
    assert len(unique)==1386
    left = sixteen.survivors(exe,list(unique.values()),34)
    assert len(left)==57
    return left


class Extension(seventeen.Extension):
    def __init__(self, g, exe):
        super().__init__(g, exe, A)

    def choices(self, chosen=frozenset()):
        # Allow selections of active rays even outside uncovered triangles.
        def extend(i, c):
            yield c
            for x in range(i,A):
                if x not in c and all(not adjacent(self.g,x,y) for y in c):
                    yield from extend(x+1,c|{x})

        # A call to super().choices() recurses on self. Instead, first meet
        # each triple and only then add arbitrary independent selections.
        for t in self.triples:
            if chosen.isdisjoint(t):
                for x in t:
                    if all(not adjacent(self.g,x,y) for y in chosen):
                        yield from self.choices(chosen|{x})
                return
        yield from extend(0,chosen)

    def impose(self, constraints):
        """Add a simultaneous list of potential conflicts to the known graph."""
        g = self.g.copy()
        labels = dict(self.h)

        def label(p):
            if isinstance(p,int):
                return p
            if p not in labels:
                h = labels[p] = len(g)
                g.append(0)
                sixteen.join(g,self.v,h)
                for x in p:
                    sixteen.join(g,x,h)
                if len(p)==2:
                    sixteen.join(g,*p)
            return labels[p]

        for x,y in constraints:
            i,j = label(x),label(y)
            if i==j:
                return None
            sixteen.join(g,i,j)
        return g

    def split(self, depth=1, hard=8):
        pairs = self.possible_pairs(depth)
        rows = sorted({frozenset(self.conflicts(s,pairs)) for s in self.choices()},key=len)
        cache = {}

        def compatible(state, options, d):
            tests = {}
            for k in options:
                trial = state|{k}
                if (trial,d) in cache:
                    continue
                g = self.impose(trial)
                if g is None:
                    cache[trial,d] = False
                else:
                    tests[trial] = g
            if tests:
                live = self.test(tests,d)
                for trial in tests:
                    cache[trial,d] = trial in live
            return frozenset(k for k in options if cache[state|{k},d])

        def visit(rows, state):
            left = []
            for row in rows:
                if not row.isdisjoint(state) or any(t<=row for t in left):
                    continue
                reduced = compatible(state,row,depth)
                if not reduced:
                    return True
                if not any(t<=reduced for t in left):
                    left.append(reduced)
            if not left:
                # Not enough exclusions to certify a witness.
                return False
            left.sort(key=len)
            branch = left[0]
            if state:
                for row in left[:2]:
                    refined = compatible(state,row,hard)
                    if len(refined)<len(branch):
                        branch = refined
            return all(visit(left,state|{q}) for q in sorted(branch,key=repr))

        return visit(rows,frozenset())


def shift(old,k):
    """Make room after the k old active rays, before the formal normals."""
    def f(i):
        return i if i<k else i+A-k

    g = [0]*(len(old)+A-k)
    for x,y in combinations(range(len(old)),2):
        if adjacent(old,x,y):
            sixteen.join(g,f(x),f(y))
    return g


def clique(g,t):
    g = g.copy()
    for x,y in combinations(t,2):
        sixteen.join(g,x,y)
    return g


def pair(g,t):
    """Insert a span-v pair and its formal normal just before the pole."""
    g = clique(g,t)
    j = len(g)-1
    g.insert(j,0)
    for x in range(j):
        if adjacent(g,x,j):
            g[x] ^= 1<<j
            g[x] |= 1<<(j+1)
    for x in (*t,j+1):
        sixteen.join(g,j,x)
    return g


def extend16():
    h = shift(sixteen.target(),16)
    z,w = 16,17
    extra = clique(h,(*sixteen.SPARE,z))
    # With a common new active triple. Optionally z also completes the spare.
    for i in range(16):
        yield clique(h,(z,w,i))
        if i not in sixteen.SPARE:
            yield clique(extra,(z,w,i))
    # No common active triple. Either w alone or both use old partners.
    for i in range(10,16):
        yield pair(extra,(i,w))
    for i,j in combinations(range(10,16),2):
        yield pair(pair(h,(i,z)),(j,w))
    # Paired together. Each needs another active neighbour.
    for i,j in combinations(range(16),2):
        yield pair(clique(clique(h,(z,i)),(w,j)),(z,w))
    for j in range(16):
        if j not in sixteen.SPARE:
            yield pair(clique(extra,(w,j)),(z,w))


def extend17(old,exe):
    k = 17
    g = shift(old,k)
    w = Extension(g,exe)

    def valid(h):
        # We have kept all triples of the old active rays.
        for x,y in combinations(range(k),2):
            if (adjacent(h,x,y) and h[x]&h[y]&((1<<k)-1)
                    and not adjacent(old,x,y)):
                return False
        for x,y in combinations(ACTIVE,2):
            both = h[x]&h[y]
            # One common active neighbour excludes any other common normal.
            if both&((1<<A)-1) and both.bit_count()>1:
                return False
        return True

    tests = {(x,y):clique(g,(x,y,k)) for x,y in combinations(range(k),2)
             if not g[x]&g[y]}
    possible = sorted(w.test({t:h for t,h in tests.items() if valid(h)},1))

    def triples(h,start):
        for j in range(start,len(possible)):
            x,y = possible[j]
            if adjacent(h,x,k) or adjacent(h,y,k):
                continue
            t = clique(h,(x,y,k))
            if valid(t):
                yield t
                yield from triples(t,j+1)

    yield from triples(g,0)
    # No new active triple. The new ray needs a partner.
    for i in range(k):
        if i not in w.matched:
            t = pair(g,(i,k))
            if valid(t):
                yield t


def check(exe,graphs):
    counts = Counter()
    for i,g in enumerate(graphs):
        checker = Extension(g,exe)
        for depth in (1,8):
            s = checker.witness(depth)
            if s is not None:
                counts[depth] += 1
                break
        else:
            if not sixteen.survivors(exe,[g],34):
                counts['graph'] += 1
            elif checker.split():
                counts['split'] += 1
            elif checker.witness(34) is not None:
                counts[34] += 1
            else:
                raise RuntimeError(f'unresolved {i} {g}')
    print('Extension results',counts,flush=True)


def smaller(exe, old):
    cases = list(extend16())
    assert len(cases)==185
    for d,count in [(1,104),(8,100)]:
        cases = sixteen.survivors(exe,cases,d)
        assert len(cases)==count
    print('From 16',len(cases),flush=True)
    check(exe,cases)
    cases = [h for g in old for h in extend17(g,exe)]
    print('From 17 before interval test',len(cases),flush=True)
    assert len(cases)==719
    cases = sixteen.survivors(exe,cases,1)
    assert len(cases)==679
    print('From 17',len(cases),flush=True)
    check(exe,cases)


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--seventeen',nargs='+',required=True)
    parser.add_argument('--eighteen',nargs='+')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        '-DKS_WIDE_INTERVALS',HERE/'filter.cpp','-o',exe],check=True)
        smaller(exe,order17(exe,args.seventeen))
        if args.eighteen:
            check(exe,representatives(exe,args.eighteen))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
