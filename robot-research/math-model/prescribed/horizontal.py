"""Prescribe one horizontal value in all cases of 030c. Supply its order-17 logs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]/'active-extension'
sys.path.insert(0,str(HERE))
import closure
import seventeen as s
import sixteen


def fifteen():
    """Both values on each old horizontal pair survive one new triangle."""
    active, H = closure.close()
    R = active | H
    cs = closure.colourings()
    assert len(cs) == 848
    full = (1 << len(cs))-1
    on = {i:sum(1 << k for k,c in enumerate(cs) if i in c) for i in R}
    B = set()
    for i,j in combinations(sorted(R),2):
        if i in H and j in H:
            continue
        x = closure.complete(i,j)
        if x not in R and x != closure.v and not closure.perp(x,closure.v):
            B.add(x)
    assert len(B) == 692
    allow = {}
    incident = {i:[] for i in R}
    for x in sorted(B):
        allow[x] = full
        for i in R:
            if closure.perp(x,i):
                allow[x] &= ~on[i]
                incident[i].append(x)
        assert allow[x]
    cases = 0
    for i in R:
        for x,y in combinations(incident[i],2):
            if closure.perp(x,y):
                counts = [(on[j] & (on[i] | allow[x] | allow[y])).bit_count()
                          for j in H]
                assert min(counts) > 0
                cases += 1
    assert cases == 27
    print('15-ray closure,',cases*len(H),'tests passed')


def choices(c, active):
    """Enumerate all independent subsets hitting the active triangles."""
    def add(selected, available):
        yield selected
        for i,x in enumerate(available):
            yield from add(selected | {x}, [y for y in available[i+1:]
                                          if not s.adjacent(c.g,x,y)])

    def cover(selected, excluded):
        for t in c.triples:
            if selected.isdisjoint(t):
                for x in t:
                    if x not in excluded:
                        more = {i for i in active if s.adjacent(c.g,x,i)}
                        yield from cover(selected | {x}, excluded | more)
                        excluded = excluded | {x}
                return
        yield from add(selected,[x for x in active if x not in selected | excluded])

    return sorted(cover(frozenset(),frozenset()),key=len)


def conflicts(S, pairs, prescription):
    yield from s.Extension.conflicts(S,pairs)
    if prescription is None:
        return
    x,b = prescription
    for i in sorted(S):
        if b:
            yield i,(x,)
        elif i != x:
            yield (i,),(x,)
    for p in pairs:
        if S.isdisjoint(p):
            if not b:
                yield x,p
            elif x not in p:
                yield (x,),p


def check(g,exe,depth,n=17):
    c = s.Extension(g,exe)
    active = range(n)
    pairs = [p for p in c.possible_pairs(depth) if max(p)<n]
    options = choices(c,active)
    known = {}
    tested = {}

    def valid(S, prescription):
        queries = {}
        for edge in conflicts(S,pairs,prescription):
            a,b = edge
            # A normal is a tuple, either (x,) or (x,y). Two normals
            # with a common defining active ray are necessarily equal.
            if isinstance(a,tuple) and isinstance(b,tuple):
                if set(a).intersection(b) or (a in c.h and c.h[a] == c.h.get(b)):
                    continue
            if isinstance(a,int) and isinstance(b,tuple):
                if a in b or ((a,) in c.h and c.h[a,] == c.h.get(b)):
                    return False
            if edge in known:
                if not known[edge]:
                    return False
            else:
                queries[edge] = c.query(a,b)
        if not queries:
            return True
        bad = c.test(queries,depth)
        known.update({edge:edge not in bad for edge in queries})
        return not bad

    for x in active:
        for b in (0,1):
            for S in options:
                if b and x in S:
                    continue
                if S not in tested:
                    tested[S] = valid(S,None)
                if tested[S] and valid(S,(x,b)):
                    assert all(len(S.intersection(t)) == 1 for t in c.triples)
                    break
            else:
                return False
    return True


def verify(exe,graphs,n=17):
    counts = Counter()
    for i, g in enumerate(graphs):
        for d in (1,8,34):
            if check(g,exe,d,n):
                counts[d] += 1
                print('case',i,'depth',d)
                break
        else:
            raise RuntimeError(f'unresolved {g}')
    print('depths',sorted(counts.items()))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    fifteen()
    counts,graphs = s.read(sys.argv[1:])
    assert counts == [776579,1477789357,133530797,28323801,16765]
    unique = {}
    for g in graphs:
        unique.setdefault(s.relabel(g),g)
    assert len(unique) == 1386
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        HERE/'filter.cpp','-o',exe],check=True)
        old = list(s.old_extensions())
        # For 16 vertices remove the edges incident with the last added
        # active ray. Keep its now unused slot so the other indices agree.
        simple = [row & ~(1<<16) for row in old[0]]
        simple[16] = 0
        assert simple == sixteen.augment(
            [row & 65535 for row in sixteen.target()[:16]]+[0],5)
        verify(exe,[simple],16)
        verify(exe,old)
        left = sixteen.survivors(exe,list(unique.values()),34)
        assert len(left) == 57
        verify(exe,left)


if __name__ == '__main__':
    main()
