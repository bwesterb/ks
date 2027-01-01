"""095c. Recover all fifteen interiors in the eleven-side case, by side moves."""
import lzma
from pathlib import Path
from collections import Counter
from itertools import combinations, permutations, product
from functools import lru_cache

import completion
from recover14 import fixed_by_index
from recover13 import INTERIOR34
from recover13 import complete, cross, decode, normal, perpendicular

HERE = Path(__file__).resolve().parent
AXES = [None] + [decode(v) for v in [(1,0,0), (0,1,0), (0,0,1)]]


def read_graph(name):
    assert ord(name[0])-63 == 15 and len(name) == 19
    adj = [set() for _ in range(15)]
    k = 0
    for j in range(15):
        for i in range(j):
            if (ord(name[1+k//6])-63) & (32 >> (k%6)):
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def recover(line):
    name, colours, *_ = line.split()
    c = list(map(int, colours))
    adj = read_graph(name)
    side = [(i,j) for i in range(15) for j in adj[i]
            if j < i and not adj[i] & adj[j]]
    assert len(side) == 11 and sum(map(len, adj)) == 22
    fixed = fixed_by_index(line)
    known = {i:decode(v) for i,v in fixed.items() if all(abs(t)==1 for t in v)}
    assert len(known) == len(set(known.values())) == 4
    start = len(fixed)
    while True:
        before = len(known)
        for i,j in side:
            if j in known:
                i,j = j,i
            if i in known and j not in known:
                h = cross(known[i], AXES[c[i]^c[j]])
                known[j] = cross(known[i], h)
        if before == len(known):
            break
    assert len(set(known.values())) == 15
    return known, start


def canonical(rays):
    """Factor out all frame symmetries, including independent sign changes."""
    return min(tuple(sorted(normal((v[a], tuple(i*x for x in v[b]),
                                    tuple(j*x for x in v[c]))) for v in rays))
               for a,b,c in permutations(range(3)) for i,j in product((-1,1), repeat=2))

def minimal_planes(rays):
    """Return all inclusion-minimal uncolourable plane sets for fixed interiors."""
    vertices = sorted(complete(rays))
    bit = {x:1<<i for i,x in enumerate(vertices)}
    g = {bit[x]:sum(bit[y] for y in vertices if perpendicular(x,y)) for x in vertices}
    triples = tuple(i|j|k for i,j,k in combinations(g,3) if g[i]&j and g[i]&g[j]&k)
    planes = sum(bit[x] for x in vertices if x not in rays)

    @lru_cache(None)
    def visit(todo, off):
        if not todo:
            return True
        options = min((b & ~off for b in todo), key=int.bit_count)
        while options:
            v = options & -options
            if visit(tuple(b for b in todo if not b&v), off | g[v]):
                return True
            options -= v
        return False

    def colourable(mask, omit=0):
        missing = (planes ^ mask) | omit
        return visit(tuple(b for b in triples if not b & missing), 0)

    result = {}

    @lru_cache(None)
    def process(p):
        if colourable(p):
            return
        k, scan = p,p
        while scan:
            v = scan & -scan
            if not colourable(k ^ v):
                k ^= v
            scan -= v
        if k not in result:
            witness = frozenset(x for x in vertices if bit[x] & k)
            essential = all(colourable(k, bit[x]) for x in rays)
            result[k] = (witness, essential)
        # Another minimal set must omit some member of k.
        while k:
            v = k & -k
            process(p ^ v)
            k -= v

    process(planes)
    process.cache_clear()
    visit.cache_clear()
    return tuple(result.values())


def check_geometry(rays):
    assert all(not b for v in rays for a,b in v)
    for v in rays:
        a,b,c = (abs(u) for u,t in v)
        assert a*a+b*b+c*c == 3*a*b*c
    pairs = [cross(x,y) for x,y in combinations(rays,2) if perpendicular(x,y)]
    assert sum(not all(map(any,v)) for v in pairs) == 11
    assert rays.isdisjoint(pairs)


def inventory(records):
    sizes = Counter()
    seen = set()
    counts = Counter()
    critical = set()
    ck = {decode(v) for v in completion.example('ck31')}
    i34 = complete({decode(v) for v in INTERIOR34})
    old = [frozenset(normal((v[a], tuple(i*x for x in v[b]),
                             tuple(j*x for x in v[c]))) for v in base)
           for base in (ck,i34)
           for a,b,c in permutations(range(3)) for i,j in product((-1,1), repeat=2)]
    for line in records:
        known, start = recover(line)
        rays = frozenset(known.values())
        assert len(rays) == 15 and all(all(map(any,v)) for v in rays), line
        sizes[start] += 1
        key = canonical(rays)
        if key in seen:
            continue
        seen.add(key)
        check_geometry(rays)
        subsets = minimal_planes(rays)
        counts[tuple(sorted(len(p) for p,_ in subsets))] += 1
        for p, essential in subsets:
            if essential:
                critical.add(canonical(p|rays))
            else:
                assert any(z <= p|rays for z in old)
    print('Fixed by logs', dict(sorted(sizes.items())))
    print('Distinct completions', len(seen), 'plane sizes', dict(sorted(counts.items())))
    print('Critical systems', len(critical), sorted(map(len, critical)), flush=True)
    return sizes, counts, critical


def examples():
    # Keep the order from the 35-ray graph in the control file.
    from sys import path
    path.insert(0,str(HERE.parent/'fields'))
    from critical_witnesses import encoded, geometry, ks
    with lzma.open(HERE.parent/'valuations'/'real46.g6.xz') as f:
        corpus = f.read().splitlines()
    assert len(corpus) == 21153
    found = set()
    for n, edges, bases in ((35,80,20), (37,85,21)):
        data = (HERE/f'eleven_side_{n}.txt').read_text().splitlines()
        v = [tuple(map(int, row.split())) for row in data]
        assert len(v) == n and all(len(x)==3 for x in v)
        g,b = geometry(v)
        assert sum(u.bit_count() for u in g.values()) == 2*edges
        assert len(b) == bases and not ks(g,b) and all(ks(g,b,i) for i in g)
        inside = sum(1<<j for j,x in enumerate(v) if all(x))
        assert inside.bit_count() == 15
        assert Counter((z & inside).bit_count() for z in b) == {0:bases-11, 2:11}
        if n == 35:
            assert encoded(g) == corpus[102]
        else:
            target = sorted(row.bit_count() for row in g.values())
            rows = [x for x in corpus if x[0]-63 == n]
            assert len(rows) == 373
            for x in rows:
                degree = [0]*n
                k = 0
                for i in range(n):
                    for j in range(i):
                        if (x[1+k//6]-63) & (32 >> (k%6)):
                            degree[i] += 1
                            degree[j] += 1
                        k += 1
                assert sorted(degree) != target
        print(n, 'rays', edges, 'pairs', bases, 'bases, critical', flush=True)
        found.add(canonical({tuple((a,0) for a in x) for x in v}))
    return found


def records():
    with lzma.open(HERE/'eleven_sides.xz', 'rt') as f:
        return f.read().splitlines()


def verify(lines):
    assert len(lines) == 1265 and Counter(lines) == Counter(records())
    sizes, counts, critical = inventory(lines)
    assert sizes == {12:290, 13:588, 14:313, 15:74}
    assert counts == {(19,):498, (21,):63, (19,19):1, (19,20):1, (22,):1}
    assert critical == examples()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify(records())
