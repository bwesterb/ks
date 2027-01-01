"""077f. Tangent certificates on a circle with repeated neighbours."""
from math import asin, sin, cos, sqrt, pi
from itertools import permutations, product
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import enclosures as enc


def words(r, m, start=()):
    if r == 1:
        yield start+(m,)
    else:
        for i in range(m+1):
            yield from words(r-1,m-i,start+(i,))


def matrices(kind,m):
    r = len(kind)
    # List copies of each mate, and extra neighbours before its successor.
    seen = set()
    for perm in set(permutations(kind)):
        if perm[0] != kind[0]:
            continue
        for sign in product((0,1), repeat=kind.count('1')):
            t = iter(sign)
            twice = [int(x=='2' or (x=='1' and next(t))) for x in perm]
            twice += [int(x)-b for x,b in zip(perm,twice)]
            for extras in words(2*r,m):
                groups = []
                n = 0
                for d,b in zip(twice,extras):
                    n += d
                    groups.append(range(n,n+b+1))
                    n += 1+b
                # Each extreme point places a whole right angle in
                # subgap i and another in its opposite group, at j.
                def column(i,j):
                    u = tuple(sorted(x%n for g in (i,j) for x in range(g-r+1,g+1)))
                    assert len(set(u)) == 2*r
                    return u
                cols = tuple(sorted({column(i,j) for h in range(r)
                               for i in groups[h] for j in groups[h+r]}))
                if cols in seen:
                    continue
                seen.add(cols)
                yield n,cols


def tangent(x):
    a=x*pi/4
    y=cos(a)
    return 2*asin(sin(a)/sqrt(2))/pi, y/(2*sqrt(1+y*y))


def choose(n,cols,r,target):
    # Floating point only proposes rational tangent points. No convex
    # optimisation assumption is used in the subsequent integer test.
    mass = [1/len(cols)]*len(cols)
    C = [tuple(int(h in col) for h in range(n)) for col in cols]
    x = [sum(a*b for a,b in zip(row,mass)) for row in zip(*C)]
    for _ in range(500):
        f,df = zip(*(tangent(t) for t in x))
        gain = [sum(df[i] for i in col) for col in cols]
        i=max(range(len(C)),key=gain.__getitem__)
        j=min((a for a in range(len(C)) if mass[a]>1.e-12),key=gain.__getitem__)
        upper = (sum(f)+gain[i]-sum(a*b for a,b in zip(df,x))-2*r/3)*1.e7
        if upper+0.001 < target:
            return tuple(min(10**11,max(0,round(t*10**11))) for t in x)
        v = tuple(a-b for a,b in zip(C[i],C[j]))
        def opt(t):
            return sum(tangent(a+t*b)[1]*b for a,b in zip(x,v) if b)
        step=mass[j]
        if opt(step)<0:
            lo=0.0
            for _ in range(30):
                mid=(lo+step)/2
                if opt(mid)<0:step=mid
                else:lo=mid
        x=[a+step*b for a,b in zip(x,v)]
        mass[i]+=step
        mass[j]-=step
    raise RuntimeError((upper,target,n,cols))

TARGET = {
 ('00',3):555519, ('10',1):382020, ('11',1):534725,
 ('100',1):508073, ('100',3):789691, ('110',2):781080,
 ('210',0):614176, ('210',1):769700, ('220',0):764039,
 ('111',1):769700, ('211',0):753938,
 ('0000',3):799801, ('1000',1):585235, ('1000',2):796533,
 ('1100',1):793524, ('1110',0):785979, ('1110',1):905701,
 ('1111',0):872643,
 ('00000',3):868066, ('10000',1):636916, ('10000',2):864734,
 ('10000',3):1034575, ('11000',1):861701, ('11000',2):1031478,
 ('11100',0):859402, ('11100',1):1019868, ('11110',0):984631,
}


@lru_cache(None)
def slope(key):
    # The tangent to f in units of a right angle.
    x = enc.pi*key/(2*10**11)
    value = enc.f(x)
    slope = enc.fp(x)*enc.pi/2
    return (value-slope*key/10**11).hi,slope.hi


def upper(angles,cols,r):
    # Sum all tangent intercepts, then maximise the linear part.
    a,b = zip(*(slope(key) for key in angles))
    z = sum(a) + max(sum(b[i] for i in c) for c in cols)
    return -(-10**7*(3*z-2*r*enc.S)//(3*enc.S))


def verify():
    counts = 0
    for (kind,m),target in TARGET.items():
        worst = 0
        for n,C in matrices(kind,m):
            y = choose(n,C,len(kind),target)
            assert len(y) == n and all(0<=v<=10**11 for v in y)
            worst = max(worst,upper(y,C,len(kind)))
            counts += 1
        print(kind,m,worst,flush=True)
        assert 0 < worst <= target
    assert counts == 3376
    print('checked',counts,'patterns')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    verify()
