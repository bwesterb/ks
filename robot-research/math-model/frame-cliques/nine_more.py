"""Any three further bases after the nine rigid frames in 057t."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
import rigid_nine as geo
from quintic import minimal


def profiles(E,G,I,v):
    """Fixed frames and the covering list for the unfixed ones, as in 057q."""
    def dot(u,w):
        return geo.dot(G,u,w)

    def normal(u,w):
        return geo.normal(I,u,w)

    def mask(x):
        return sum(1 << j for j,u in enumerate(v) if not dot(x,u))

    old = list(map(mask,v))
    strong = {}
    for u,w in combinations(v,2):
        x = normal(u,w)
        strong[mask(x)] = x
    assert len(set(old))==27 and set(old)<=strong.keys()
    external = sorted(strong.keys()-set(old))
    assert max(a.bit_count() for a in external)==3
    labels = [0]+[1 << i for i in range(27)]+sorted(strong)
    index = {x:i for i,x in enumerate(labels)}
    fixed = {}

    def record(a,b,c,x,y,z):
        f = tuple(sorted(index[h] for h in (a,b,c)))
        assert len(set(f))==3
        fixed[f] = {index[a]:x,index[b]:y,index[c]:z}

    # At least two strong slots, allowing old rays.
    for a,b in combinations(sorted(strong),2):
        x,y = strong[a],strong[b]
        if not dot(x,y):
            z = normal(x,y)
            record(a,b,mask(z),x,y,z)

    # External strong slot, two weak slots with nonempty masks.
    pairs = {(i,j):dot(v[i],v[j]) for i,j in combinations(range(27),2)}
    for a in external:
        x = strong[a]
        d,q = dot(x,x),[dot(u,x) for u in v]
        for (i,j),r in pairs.items():
            if q[i] and q[j] and d*r==q[i]*q[j]:
                y,z = normal(x,v[i]),normal(x,v[j])
                b,c = mask(y),mask(z)
                if b==1 << i and c==1 << j:
                    assert not dot(y,z)
                    record(a,b,c,x,y,z)

    # A disjoint tenth base with no transverse triple has only these
    # allowed slots. Five contacts force a fixed frame.
    allowed = {i for i,t in enumerate(labels) if t not in old
               and not any((t >> a)&(t >> b)&1 for a,b in E)}
    counts = Counter(sum(labels[j].bit_count() for j in f)
                     for f in fixed if set(f)<=allowed)
    assert max(counts)<=5

    other = list(combinations(range(1,28),3))
    other += [(i+1,i+1,index[a]) for i,a in enumerate(old)]
    other += [(0,i+1,index[a]) for a in external
              for i in range(27) if not a >> i & 1]
    return labels,fixed,other,counts[5]


def supports(edges,labels):
    adjacent = [sum(1 << (sum(e)-i) for e in edges if i in e) for i in range(27)]

    def choose(i,selected,excluded):
        if i==9:
            yield selected
        else:
            for j in geo.BASES[i]:
                if not excluded >> j & 1:
                    yield from choose(i+1,selected | (1 << j),excluded | adjacent[j])

    colorings = list(choose(0,0,0))
    return [sum(1 << i for i,c in enumerate(colorings) if not c & a)
            for a in labels]


def exceptions(P,frames):
    """Use the 057q checker with the dimensions of this geometry."""
    r = P[0].bit_length()
    lines = [f'{len(P)} {len(frames)}']
    lines += [format(p,f'0{r}b') for p in P]
    lines += [' '.join(map(str,f)) for f in frames]
    with TemporaryDirectory() as d:
        exe = Path(d)/'triples'
        source = Path(__file__).with_name('three_more.cpp')
        run(['g++','-std=c++17','-O3','-march=native',
             f'-DNINE_LABELS={len(P)}',f'-DNINE_COLOURINGS={r}',
             source,'-o',exe],check=True)
        result = run([exe],input='\n'.join(lines)+'\n',text=True,
                     capture_output=True,check=True)
    for row in result.stdout.splitlines():
        yield tuple(frames[j] for j in map(int,row.split()))


def check(case,E,G,I,v):
    labels,fixed,other,five = profiles(E,G,I,v)
    P = supports(E,labels)
    rest = list(minimal(P,other))
    counts = Counter()
    for a,b,c in exceptions(P,sorted(fixed)+rest):
        assert all(f in fixed for f in (a,b,c))
        for i,j,k in product(a,b,c):
            if not (P[i] & P[j] & P[k]):
                continue
            x,y,z = fixed[a][i],fixed[b][j],fixed[c][k]
            if geo.dot(G,x,y) and geo.dot(G,y,z) and geo.dot(G,z,x):
                counts[len({a,b,c})] += 1
                break
        else:
            raise AssertionError((case,a,b,c))
    row = (five,P[0].bit_length(),len(labels),len(fixed),len(rest),
           counts[1],counts[2],counts[3])
    print(case,*row,flush=True)
    return row


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for c,s,E in geo.inputs():
        geom = geo.geometry(c,s,E)
        if geom is not None and (len(sys.argv)==1 or str(c) in sys.argv[1:]):
            check(c,E,*geom)
