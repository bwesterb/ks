"""Classify six-base equality by the nine abstract patterns of 057b."""
from collections import defaultdict
from itertools import chain, combinations, permutations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

assert __debug__
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'zero-arcs'))
from five_patterns import contexts, vertices


def incidence(H, p):
    return tuple(sum(1 << p[i] for i,t in enumerate(H) if v in t)
                 for v in range(vertices(H)))


def six():
    reps = {}
    for H in contexts(5):
        if any(len(t)!=3 for t in H):
            continue
        n = vertices(H)
        for old in (2,1,0):
            for shared in combinations(range(n),old):
                if old==2:
                    reached = {shared[0]}
                    for _ in range(3):
                        reached.update(set().union(*(t for t in H if reached.intersection(t))))
                    if shared[1] in reached:
                        continue
                G = H + (shared+tuple(range(n,n+3-old)),)
                key = min(tuple(sorted(incidence(G,p))) for p in permutations(range(6)))
                reps.setdefault(key,G)
    return list(reps.values())


def symmetries(H):
    m = incidence(H,range(6))
    for p in permutations(range(6)):
        r = incidence(H,p)
        if sorted(m)==sorted(r):
            yield r


def markings(H):
    m = incidence(H,range(6))
    group = list(symmetries(H))
    seen = set()
    for x,y in combinations(range(vertices(H)),2):
        if m[x]&m[y] or max(m[x].bit_count(),m[y].bit_count())>3:
            continue
        key = min(tuple(sorted((r[x],r[y]))) for r in group)
        if key not in seen:
            seen.add(key)
            yield x,y


def encode(H):
    return ' '.join(''.join(chr(65+i) for i in t) for t in H)


def decode(s):
    return tuple(tuple(ord(c)-65 for c in t) for t in s.split())


def autos(H,x,y):
    # Assign all unmarked vertices individually within each incidence class.
    m = incidence(H,range(6))
    for r in symmetries(H):
        if {r[x],r[y]}!={m[x],m[y]}:
            continue
        def blocks(v):
            return [[i for i in range(len(v)) if v[i]==j and i not in (x,y)]
                    for j in sorted(set(m))]
        sources = list(chain.from_iterable(blocks(r)))
        for g in product(*(permutations(a) for a in blocks(m))):
            d = dict(zip(sources,chain.from_iterable(g)))
            d[x],d[y] = (x,y) if r[x]==m[x] else (y,x)
            yield tuple(d[i] for i in range(len(m)))


def image(G,p):
    return tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in G))


def solve(text):
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'check'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        ROOT/'equality_search.cpp','-o',exe],check=True)
        return subprocess.run([exe],input=text,text=True,stdout=subprocess.PIPE,
                              check=True).stdout.splitlines()


def main():
    Hs = six()
    marked = [(x,y,H) for H in Hs for x,y in markings(H)]
    print('incidences',len(Hs),'markings',len(marked),flush=True)
    assert (len(Hs),len(marked))==(50,569)
    marked.sort(key=lambda t:(t[0],t[1],encode(t[2])))
    lines = solve(''.join(f'{x} {y} {encode(H)}\n' for x,y,H in marked))
    assert lines.pop()==f'total {len(marked)}'
    families = defaultdict(set)
    for line in lines:
        left, right = line.split(':')
        x,y,h = left.split(maxsplit=2)
        assert (int(x),int(y))==(1,3)
        families[decode(h)].add(decode(right))
    print('minimal extensions',len(lines))
    assert sum(map(len,families.values()))==len(lines)==200224
    reps = []
    for H,cases in families.items():
        group = list(autos(H,1,3))
        while cases:
            G = min(cases)
            orbit = {image(G,p) for p in group}
            assert orbit<=cases
            cases.difference_update(orbit)
            reps.append(f'{encode(H)} : {encode(G)} : {len(orbit)}')
    assert len(reps)==9
    for line in sorted(reps):
        print(line)
    assert sorted(reps)==(ROOT/'equality_patterns.txt').read_text().splitlines()


if __name__=='__main__':
    main()
