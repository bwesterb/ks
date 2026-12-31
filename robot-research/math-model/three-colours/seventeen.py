"""Classify the graphs from covered_colours.cpp and enumerate completions."""
from collections import Counter
from itertools import product, permutations, combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'small-cuts'))
from boundary import equivalent


def sign(t):
    s = next(x for x in t if x)
    return tuple(x if s>0 else -x for x in t)


Y = sorted({sign(t) for t in product(range(-1,2),repeat=3) if any(t)})
bodies = sorted(t for t in Y if all(t))
frames = tuple(product(permutations(range(3)), product([1,-1], repeat=2)))


def transform(t,p,u):
    return sign(tuple(t[i]*s for i,s in zip(p,(1,*u))))


def form(ext):
    return min(tuple(sorted(transform(t,p,u) for t in ext)) for p,u in frames)


def extra(a):
    return [sign(tuple(x*(-2 if i==j else 1) for i,x in enumerate(t)))
            for t,j in zip(bodies,a)]


def graph(a):
    return [sum(1<<j for j,y in enumerate(a) if sum(p*q for p,q in zip(x,y))==0)
            for x in a]


def match(h,g):
    return equivalent(h,{},g,{})


def inspect(stream):
    full = graph(Y)
    faces = [i for i,t in enumerate(Y) if sum(map(abs,t))==2]
    i,j = next((i,j) for i,j in combinations(faces,2) if full[i]>>j&1)
    partial = full.copy()
    partial[i] ^= 1<<j
    partial[j] ^= 1<<i
    records = []
    for line in stream:
        g = list(map(int,line.split()))
        assert len(g)==17
        keep = [i for i,x in enumerate(g) if x.bit_count()!=2]
        assert len(keep)==13
        core = [sum(1<<j for j,y in enumerate(keep) if g[x]>>y&1) for x in keep]
        if match(core,full):
            records.append(g)
        else:
            assert match(core,partial)
            assert sum(x.bit_count() for x in g)==62
    assert len(records)==6
    return records


def verify(stream):
    survivors = inspect(stream)
    counts, reps = Counter(), {}
    for a in product(range(3),repeat=4):
        e = extra(a)
        key = form(e)
        counts[key] += 1
        reps.setdefault(key,a)
    assert len(counts)==6
    for key,count in counts.items():
        g = graph(Y+list(key))
        assert len(set(Y+list(key)))==17
        assert sum(x.bit_count() for x in g)==64
        hits = [h for h in survivors if match(g,h)]
        assert len(hits)==1
        survivors.remove(hits[0])
        print(''.join(map(str,reps[key])),count)
    assert not survivors


if __name__=='__main__':
    data = list(sys.stdin)
    assert len(data)==11
    verify(data)
