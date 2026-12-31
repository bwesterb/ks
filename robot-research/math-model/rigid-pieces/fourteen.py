"""Check the markings left over at fourteen by components.cpp.

Run with Python 3.10+ and SymPy. The computations use integer polynomials.
"""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'valuations'))
from path_polynomials import graph, starts, equations
from sympy.polys.rings import ring
from sympy import ZZ

POLY,z,x,y=ring("z,x,y",ZZ)


def rows(stream):
    for line in stream:
        first,last=line.split(' | ')
        n,s,b,*rest=first.split()
        n=int(n)
        assert ord(s[0])-63==n
        def members(k):
            return {i for i in range(n) if int(k)>>i&1}
        marks=members(b)
        pairs=[members(p) for p in rest]
        assert all(len(p)==2 and p<=marks for p in pairs)
        yield s,graph(s),marks,pairs,list(map(members,last.split()))


def local(g,marks,pairs):
    mate={i:j for pair in pairs for i in pair for j in pair-{i}}
    wings=[(a,b,c) for a,h in enumerate(g) if a not in marks
           for b in sorted(h&marks) for c in sorted(g[b]&h&marks)]
    for a,b,c in wings:
        for w in sorted(g[a]&marks-{b,c}):
            for p in sorted(g[b]&mate.keys()):
                q=mate[p]
                labels=(a,b,c,w,p,q)
                if q in g[w] and len(set(labels))==6:
                    return 'one',labels
    for a,b,c in wings:
        if b not in mate:
            continue
        for d,e,f in wings:
            if d not in g[a]:
                continue
            h=mate[b]
            labels=(a,b,c,d,e,f,h)
            if len(set(labels))!=7:
                continue
            if e in g[h]:
                return 'direct',labels
            if e in mate and mate[e] in g[h] and mate[e] not in labels:
                return 'both',(*labels,mate[e])
    return None


def cheap(marks,bad,order):
    if order!=14:
        return None
    for k in (4,5):
        for multiset in combinations_with_replacement(sorted(marks),k):
            if k==5 and len(set(multiset))==5:
                continue
            if all(sum(i in a for i in multiset)>=2 for a in bad):
                return 'weights'+str(k),multiset
    return None


def positive(g):
    for key,steps in starts(g,2):
        a,b,u,v=key
        if v in g[u]:
            continue
        for p in equations(key,steps,(POLY.zero,POLY.one,z,x,y)):
            if len({c>0 for c in p.values()})==1:
                return 'sign',(key,str(p))
    return None


def check(stream):
    counts=Counter()
    for s,g,b,pairs,bad in rows(stream):
        assert len(g)==14
        cert=local(g,b,pairs) or cheap(b,bad,14) or positive(g)
        assert cert,(s,b,pairs)
        counts[cert[0]]+=1
        print(s,*cert)
    print(sorted(counts.items()))
    assert counts=={'one':4,'direct':1,'both':1,'weights4':1,
                    'weights5':2,'sign':6}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check(sys.stdin)
