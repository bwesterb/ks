"""056bb. Generate every connected ordinary component for the active search."""
from collections import Counter
from itertools import combinations, permutations, product
import runpy
import subprocess
import sys

from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]

flat = runpy.run_path(str(ROOT / 'flat-data' / 'check.py'))
# The base order fixes the labels sent to the active search.
PENTAGON = ((0,1,5),(1,2,6),(2,3,7),(3,4,8),(4,0,9))
PATH = ((0,4,5),(0,1,6),(1,2,7),(2,3,8),(3,9,10))
FORK = ((0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10))
TREES = (
    ((0,5,6),(1,7,8),(2,9,10),(3,11,12),(2,3,4),(0,1,4)),
    ((0,5,6),(1,7,8),(2,9,10),(3,4,11),(2,3,12),(0,1,4)),
    ((0,5,6),(1,7,8),(2,9,10),(2,3,11),(1,4,12),(0,3,4)),
    ((0,5,6),(1,7,8),(2,3,9),(2,4,10),(1,4,11),(0,3,12)),
)
SEVEN = (PENTAGON,*TREES,PATH,FORK)


def codes_of(bases):
    """Ordinary codes in ray order. These occupy the first 4 or 5 labels."""
    counts = Counter(v for row in bases for v in row)
    centres = {i for i in counts if counts[i] == 2}
    assert centres == set(range(len(centres)))
    out = []
    for i in sorted(centres):
        q = sorted(len(centres.intersection(row))-1 for row in bases if i in row)
        out.append(10*q[1]+q[0])
    return tuple(out)


def symmetries(bases,count):
    """Permute ordinary labels, then private slots within each image base."""
    common = [set(range(count)).intersection(row) for row in bases]
    assert len({tuple(sorted(x)) for x in common}) == len(bases)
    private = [[i for i in row if i>=count] for row in bases]
    for perm in permutations(range(count)):
        targets = [{perm[i] for i in row} for row in common]
        if any(s not in common for s in targets):
            continue
        images = [private[common.index(s)] for s in targets]
        for slots in product(*(permutations(x) for x in images)):
            auto = list(perm)+[0]*(3*len(bases)-2*count)
            for before,after in zip(private,slots):
                for i,j in zip(before,after):
                    auto[i] = j
            yield auto


def cores(bases,b):
    count = len(codes_of(bases))
    high = 3*len(bases)-count
    g = [set() for _ in range(high+1)]
    for row in bases:
        for i,j in combinations(row,2):
            g[i].add(j)
            g[j].add(i)
    autos = list(symmetries(bases,count))

    def allowed(i,j):
        return (i not in g[j] and not g[i]&g[j] and
                not any(g[j]&g[t] for t in g[i]))

    pairs = [(i,j) for i,j in combinations(range(high),2) if allowed(i,j)]

    def extend(start=0,edges=()):
        yield edges
        for t,(i,j) in enumerate(pairs[start:],start):
            if i in g[high] or j in g[high] or not allowed(i,j):
                continue
            g[i].add(j)
            g[j].add(i)
            yield from extend(t+1,edges+((i,j),))
            g[i].remove(j)
            g[j].remove(i)

    for size in range(b+1):
        for P in combinations(range(count,high),size):
            if any(g[i]&g[j] or i in g[j] for i,j in combinations(P,2)):
                continue
            images = [tuple(sorted(a[x] for x in P)) for a in autos]
            if min(images)<P:
                continue
            keep = [a for a,image in zip(autos,images) if image==P]
            for i in P:
                g[i].add(high)
                g[high].add(i)
            for edges in extend():
                if any(tuple(sorted(tuple(sorted((a[x],a[y]))) for x,y in edges))<edges
                       for a in keep):
                    continue
                yield P,edges
            for i in P:
                g[i].remove(high)
                g[high].remove(i)


def check_shapes(n):
    count = 34-n
    expected = set()
    for graph in flat['graphs'](9,count):
        comps = [g for g in graph if len(g)>1]
        if len(comps)==1:
            expected.add(comps[0])
    seen = set()
    for B in SEVEN:
        if len(codes_of(B)) != count:
            continue
        masks = tuple(sum(1<<j for j,R in enumerate(B) if i!=j and set(Q)&set(R))
                      for i,Q in enumerate(B))
        seen.add(flat['canon'](masks))
    assert seen == expected and len(seen)==(5 if n==29 else 2)


def records(n):
    check_shapes(n)
    for tag,B in enumerate(SEVEN):
        if len(codes_of(B))!=34-n:
            continue
        for b in (2,3):
            prefix = [tag,len(B),34-n,b,*(i for row in B for i in row)]
            seq = list(cores(B,b))
            print(tag,b,len(seq),file=sys.stderr,flush=True)
            for P,edges in seq:
                row = [*prefix,sum(1<<i for i in P),len(edges),*(z for e in edges for z in e)]
                yield ' '.join(map(str,row))+'\n'


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (3,4) or sys.argv[2] not in ('29','30'):
        raise SystemExit('Run python3 -B active_components.py /tmp/check 29')
    n = int(sys.argv[2])
    lines = list(records(n))
    assert len(lines)==(2971 if n==29 else 189)
    if len(sys.argv)==4:
        assert n==30 and sys.argv[3] in ("5","6")
        lines = [row for row in lines if row.startswith(sys.argv[3]+" ")]
        assert len(lines)==(124 if sys.argv[3]=="5" else 65)
    subprocess.run([sys.argv[1]],input=''.join(lines),text=True,check=True)
