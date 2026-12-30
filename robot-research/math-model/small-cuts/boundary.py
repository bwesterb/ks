"""Small 2-, 3- and 4-types for 054, 054b and 054c. Python 3.10+ and C++20."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def triangles(g):
    return {2**i | 2**j | (g[i]&g[j]) for i in range(len(g)) for j in range(i)
            if g[i]>>j&1 and g[i]&g[j]}


def choices(g, omit=0, prescribed=0):
    """Independent sets hitting every remaining triangle. No extra choices needed
    for zero prescriptions. Supply any required ones at the start."""
    bases = [t for t in triangles(g) if t&omit == 0]
    forbidden = omit
    for i,adj in enumerate(g):
        if prescribed>>i&1:
            forbidden |= adj
    if prescribed & forbidden:
        return

    def visit(selected,blocked):
        for t in bases:
            if not selected&t:
                q = t & ~blocked
                while q:
                    x = q & -q
                    yield from visit(selected|x, blocked|g[x.bit_length()-1])
                    q -= x
                return
        yield selected

    yield from visit(prescribed, forbidden)


def boundary(g, terminals):
    ans = set()
    for i in range(1<<len(terminals)):
        s = sum(1<<x for j,x in enumerate(terminals) if i>>j&1)
        z = sum(1<<x for j,x in enumerate(terminals) if not i>>j&1)
        if any(not c&z for c in choices(g,prescribed=s)):
            ans.add(i)
    return ans


def equivalent(g,marks,h,targets):
    """Exact marked graph isomorphism. Marks with identical numbers may permute."""
    if len(g)!=len(h):
        return False

    def extend(f):
        if len(f)==len(g):
            return True
        i = max(set(range(len(g)))-f.keys(),
                key=lambda i: sum(g[i]>>u&1 for u in f))
        return any(marks.get(i)==targets.get(j)
                   and g[i].bit_count()==h[j].bit_count()
                   and all((g[i]>>u&1)==(h[j]>>v&1) for u,v in f.items())
                   and extend({**f,i:j})
                   for j in set(range(len(h)))-set(f.values()))

    return extend({})


def unordered(g,mark,h,target):
    return equivalent(g,dict.fromkeys(mark,1),h,dict.fromkeys(target,1))


def covered(work,n):
    exe=work/'covered'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',
                    ROOT/'connectivity'/'low_degree_mates.cpp','-o',exe],check=True)
    data = subprocess.check_output([exe,'--list',str(n)])
    for line in data.splitlines():
        yield list(map(int,line.split()))


def all_small(work):
    exe=work/'small'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20','-DKS_INTERIORS=10',
                    ROOT/'interior'/'generate.cpp','-o',exe],check=True)
    data=subprocess.check_output([exe],stderr=subprocess.DEVNULL)
    for line in data.splitlines():
        g=[0]*(line[0]-63)
        bits=iter((x-63)>>k&1 for x in line[1:] for k in range(5,-1,-1))
        for j in range(len(g)):
            for i in range(j):
                if next(bits):
                    g[i] |= 1<<j
                    g[j] |= 1<<i
        if all(x.bit_count()>=2 for x in g):
            yield g


def graph(n,triples,edges):
    g=[0]*n
    for i,j in [p for t in triples for p in combinations(t,2)]+edges:
        g[i] |= 1<<j
        g[j] |= 1<<i
    return g


clifton = graph(8,[(2,5,7),(3,4,6)],[(0,6),(0,7),(1,4),(1,5),(2,3)])
implies = graph(10,[(0,8,9),(2,5,7),(3,4,6)],
                [(1,6),(1,7),(1,8),(2,9),(3,9),(4,5)])
joined = graph(6,[(0,1,4),(2,3,5)],[(4,5)])
fork = graph(8,[(0,4,7),(1,3,7),(2,5,6)],[(3,6),(4,5)])
bad11 = [
    (graph(11,[(0,8,9),(1,7,10),(2,5,9),(3,4,6)],
           [(2,10),(3,10),(4,8),(5,6),(7,8)]), (0,1,9)),
    (graph(11,[(0,9,10),(1,8,10),(2,5,7),(3,4,6)],
           [(2,9),(3,9),(4,8),(5,8),(6,7)]), (0,1,10))]
bad13 = [
    (graph(13,[(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(5,11,12)],
           [(4,11),(6,9),(7,9),(7,11),(10,12)]), (3,5,8)),
    *( (graph(13,[(0,1,2),(0,3,4),(5,6,7),(5,8,9),(10,11,12)],
              [(1,6),(2,10),(4,11),(7,10),(9,11),*extra]), (0,5,12))
       for extra in [[(2,8),(3,7)],[(3,8)]] )]
bad14 = graph(14,[(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(5,9,11),(7,12,13)],
              [(4,12),(6,13),(8,9),(10,13),(11,12)])


def pair_test(work):
    counts=Counter()
    for g in all_small(work):
        n=len(g)
        counts[n]+=1
        for i,j in combinations(range(n),2):
            s=(1<<i)|(1<<j)
            if any(not s>>u&1 and x.bit_count()<3 for u,x in enumerate(g)):
                continue
            for x,y in [(i,j),(j,i)]:
                if not any(not c>>y&1 for c in choices(g,prescribed=1<<x)):
                    assert equivalent(g,{x:1,y:2},implies,{1:1,0:2})
                    counts['implication']+=1
            if g[i]>>j&1 or list(choices(g,prescribed=s)):
                continue
            if all(list(choices(g,omit=1<<k,prescribed=s)) for k in range(n)
                   if k not in (i,j)):
                assert unordered(g,(i,j),clifton,(0,1))
                counts['incompatible']+=1
    assert counts['implication']==counts['incompatible']==1
    print('Minimum degree two',sorted((k,v) for k,v in counts.items() if isinstance(k,int)))


def zero_test(g,sel,counts):
    n=len(g)
    ts=triangles(g)
    blocked=[]
    for B in combinations(range(n),3):
        q=sum(1<<i for i in B)
        if q in ts or any(not c&q for c in sel):
            continue
        assert n==11 and any(unordered(g,B,h,H) for h,H in bad11)
        counts['bad11']+=1
        blocked.append(B)
    assert len(blocked)<=1
    if n>8:
        return
    for k in range(4,n+1):
        for B in combinations(range(n),k):
            q=sum(1<<i for i in B)
            if any(not c&q for c in sel):
                continue
            if not all(any(c&q==1<<i for c in sel) for i in B):
                continue
            if not all(any(not c&q for c in choices(g,omit=1<<i))
                       for i in range(n) if i not in B):
                continue
            assert k==4
            assert unordered(g,B,joined,(0,1,2,3)) or unordered(g,B,fork,(0,1,2,7))
            counts['four',n]+=1


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        pair_test(work)
        counts=Counter()
        for g in covered(work,15):
            n=len(g)
            counts[n]+=1
            if n==15:
                # Only five disjoint bases could lower the base minimum.
                if len(triangles(g))>5:
                    continue
                counts['disjoint']+=1
            sel=list(choices(g))
            assert sel
            if n<=11:
                zero_test(g,sel,counts)
            cols=[sum(1<<j for j,s in enumerate(sel) if s>>i&1) for i in range(n)]
            assert len(set(cols))==n  # no two vertices always equal
            full=(1<<len(sel))-1
            for i,j,k in combinations(range(n),3):
                u,v,w=cols[i],cols[j],cols[k]
                if not (u|v|w==full and u&v and u&w and v&w and
                        u&~v&~w and v&~u&~w and w&~u&~v):
                    continue
                B=(i,j,k)
                counts['pair-full',n]+=1
                if n==15:
                    assert u&v&w
                if n<=13:
                    assert any(unordered(g,B,h,H) for h,H in bad13)
                if n==14 and not u&v&w:
                    q=sum(1<<i for i in B)
                    if all(any(not c&q for c in choices(g,omit=1<<i))
                           for i in range(n) if i not in B):
                        counts['nae14']+=1
                        assert unordered(g,B,bad14,(3,5,7))
        print('Covered',[(i,counts[i]) for i in range(3,16)])
        print('Other tests',{k:v for k,v in counts.items() if not isinstance(k,int)})
        assert counts['bad11']==2 and counts['four',6]==counts['four',8]==1
        assert counts['pair-full',13]==3 and counts['nae14']==1
        assert counts[15]==54227 and counts['disjoint']==2093


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
