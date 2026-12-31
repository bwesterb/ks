"""Independent triples among one-failure colourings on exact examples."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'island-skeleton'))
from generators import system, graph, rows, bits


def rounds(g, t):
    full = sum(g)
    n = 0
    while t!=full:
        more = sum(x for x in g if not x&t and (g[x]&t).bit_count()>=2)
        if not more:
            return 0
        n += 1
        t |= more
    return n


def two_blockers(g, t):
    for s in t:
        a,b = [x for x in t if x!=s]
        x,y = g[s]&g[a], g[s]&g[b]
        if x and y and g[x]&y:
            return True
    return False


def check(name):
    g,bases,_ = system() if name=='cubic39' else graph(name)
    selected = {s for f in bases for s in rows(g,[b for b in bases if b!=f])}
    good = {}
    for t in combinations(g,3):
        q = sum(t)
        if any(g[x]&q for x in t):
            if name=="peres33":
                assert not rounds(g,q)
            continue
        d = rounds(g,q)
        if d:
            good[q] = d,two_blockers(g,t)
    print(name,len(good),sum(b for d,b in good.values()))
    profile = Counter()
    shortest = Counter()
    for s in selected:
        choices = [good[q] for q in map(sum,combinations(bits(s),3)) if q in good]
        assert choices
        profile[s.bit_count(),len(choices)] += 1
        shortest[min(d for d,_ in choices),min((d for d,b in choices if b),default=None)] += 1
    for size in sorted({k for k,m in profile}):
        occ = [m for k,m in profile if size==k]
        print(size, sum(profile[size,m] for m in occ), min(occ), max(occ))
    print(shortest)


def output(g):
    labels = list(g)
    seq = [int(bool(x&g[y])) for j,y in enumerate(labels) for x in labels[:j]]
    seq += [0]*(-len(seq)%6)
    encoded = [int(''.join(map(str,seq[i:i+6])),2) for i in range(0,len(seq),6)]
    print(''.join(chr(k+63) for k in [len(g),*encoded]))


def moving():
    file = Path(__file__).resolve().parents[2]/'experiments/rigidity/moving36-whole.txt'
    r = [list(map(int,l.split())) for l in file.read_text().splitlines() if not l.startswith('#')]
    return {1<<i:sum(1<<j for j,y in enumerate(r) if sum(a*b for a,b in zip(x,y))==0)
            for i,x in enumerate(r)}


if __name__=='__main__':
    names = ('ck31','peres33','cubic39')
    if sys.argv[1:]==['--graphs']:
        for name in names:
            g,bases,_ = system() if name=='cubic39' else graph(name)
            output(g)
        output(moving())
    else:
        for name in names:
            check(name)
