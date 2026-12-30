"""Check 030 from the context enumeration, or the independent graph run."""
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'active-rays'))
from verify import isomorphic

# Labels of the survivor in the order of the context search.
A = 16
PAIRS = [(2*i,2*i+1) for i in range(5)]
TRIPLES = [(0,2,4),(0,6,10),(3,8,11),(10,11,12),
           (5,12,13),(9,13,14),(7,14,15)]
SPARE = (1,15)
V = 21
H = range(A,V)
CHOSEN = {0,8,12,14,17,18,19}


def join(g,x,y):
    assert x != y
    g[x] |= 1 << y
    g[y] |= 1 << x


def augment(active,k):
    n = len(active)
    v = n+k
    g = active + [0]*(k+1)
    for i in range(k):
        assert g[2*i] >> (2*i+1) & 1
        for x in (2*i,2*i+1,v):
            join(g,n+i,x)
    return g


def target():
    g = [0]*A
    for t in TRIPLES:
        for i,j in combinations(t,2):
            join(g,i,j)
    for i,j in PAIRS+[SPARE]:
        join(g,i,j)
    return augment(g,len(PAIRS))


def survivors(exe,graphs,depth):
    inp = ''.join(' '.join(map(str,[len(g)]+g))+'\n' for g in graphs)
    p = subprocess.run([exe,str(depth)],input=inp,text=True,
                       stdout=subprocess.PIPE,check=True)
    lines = p.stdout.splitlines()
    assert lines.pop() == f'total {len(graphs)}'
    return [graphs[int(z)] for z in lines]


def context_search(path):
    lines = Path(path).read_text().splitlines()
    assert lines.pop(0) == 'n bare nodes covers tests survivors'
    assert list(map(int,lines.pop().split())) == [
        16,149459,129854086,8657183,2249155,336]
    assert len(lines) == 336
    graphs = []
    for line in lines:
        tag,n,k,*masks = line.split()
        assert tag == 'SURVIVOR' and int(n) == A == len(masks)
        graphs.append(augment(list(map(int,masks)),int(k)))
    return graphs


def strict(g):
    # Forbid a cycle of strictly increasing squared projections.
    mate = {}
    for h in range(A,len(g)-1):
        i,j = [x for x in range(A) if g[h]>>x & 1]
        assert i not in mate and j not in mate
        mate[i],mate[j] = j,i
    live = set(mate)
    while live:
        keep = {x for x in live if any(y != x and g[mate[x]]>>y & 1 for y in live)}
        if keep == live:
            return False
        live = keep
    return True


def graph_search(path):
    lines = Path(path).read_text().splitlines()
    counts = list(map(int,lines.pop().split()))
    assert counts == [16,369575341,128875255,4123936760,11735666,412]
    assert counts[-1] == len(lines)
    print('graph counts',counts)
    graphs = []
    for line in lines:
        tag,n,u,t,*masks = line.split()
        assert tag=='survivor' and int(n)==A and len(masks)==A+int(t)+1
        g = list(map(int,masks))
        if strict(g):
            graphs.append(g)
    assert len(graphs) == 404
    print('after strict order',len(graphs))
    return graphs


def extension(exe):
    g = target()
    for t in TRIPLES + [(i,j,h) for (i,j),h in zip(PAIRS,H)]:
        assert len(CHOSEN.intersection(t)) == 1
    assert all(not (g[i]>>j & 1) for i,j in combinations(CHOSEN,2))

    # Context-first search may have discarded redundant active edges.
    extra = []
    for i,j in combinations(range(A),2):
        if not (g[i]>>j & 1):
            q = g.copy()
            join(q,i,j)
            extra.append(q)
    assert len(extra) == 93
    assert not survivors(exe,extra,1)

    blocked = []
    for i,j in combinations(sorted(CHOSEN),2):
        q = g.copy()

        def horizontal(x):
            old = [h for h in H if q[x]>>h & 1]
            if old:
                return old[0]
            h = len(q)
            q.append(0)
            join(q,h,x)
            join(q,h,V)
            return h

        if j in H:
            # Two chosen horizontals, or one chosen active and a horizontal.
            join(q,i,j)
        else:
            # Two forced-zero horizontal directions.
            join(q,horizontal(i),horizontal(j))
        blocked.append(q)
    assert len(blocked) == 21
    assert not survivors(exe,blocked,1)
    print('93 extra edges and 21 possible colouring conflicts all excluded.')


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv) != 3 or sys.argv[1] not in ('contexts','graphs'):
        raise SystemExit('Run sixteen.py contexts FILE or sixteen.py graphs FILE')
    graphs = (context_search if sys.argv[1]=='contexts' else graph_search)(sys.argv[2])
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        HERE/'filter.cpp','-o',exe],check=True)
        left = survivors(exe,graphs,34)
        assert len(left) == 1, len(left)
        assert isomorphic(left[0],target())
        print('The sole survivor matches the specified graph.')
        extension(exe)


if __name__ == '__main__':
    main()
