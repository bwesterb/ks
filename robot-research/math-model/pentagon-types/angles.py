"""Restrictions on two pentagon types for eleven bases, 055."""
from collections import Counter
from functools import lru_cache
from itertools import product

I = range(5)
S = 10**7
# Squared-overlap caps for prescribed pairs, 027h. Round up.
ratios = ((0,1),(0,1),(1,9),(1,5),(558**2,10**6),
          (69**2,10**4),(49,64),(31**2,33**2),(1599**2,1600**2),(1,1))
U = [(S*p+q-1)//q for p,q in ratios]


@lru_cache(None)
def options(b, r, left, right, edge):
    # At x the three rows choose x with the left opposite ray,
    # x alone, or x with the right opposite ray, respectively.
    k = b-r
    out = {}
    for y,s,z in product((0,1), repeat=3):
        if not (y or s or z):
            continue
        if not s and ((y and not left) or (z and not right)):
            continue
        row = (y,s,z)
        lo = [0]*3
        budgets = k-left,k-edge,k-right
        assert min(budgets)>=0
        hi = [S if allowed else U[m] for allowed,m in zip(row,budgets)]
        if sum(row)==1:
            j = row.index(1)
            lo[j] = S-U[k+int(j==1 and not edge)]
        if min(hi)>0 and sum(hi)>=S:
            out[row] = (lo,hi)
    return out


@lru_cache(None)
def both(b, left, right):
    rows = []
    first,second = options(b,*left),options(11-b,*right)
    for a,(L,H) in first.items():
        for d,(l,h) in second.items():
            if any(x and y for x,y in zip(a,d)):
                continue
            lo = tuple(map(max,L,l))
            hi = tuple(map(min,H,h))
            if any(x>y for x,y in zip(lo,hi)) or sum(hi)<S:
                continue
            rows.append((tuple(x-y for x,y in zip(a,d)),lo,hi))
    return rows


def possible(choices):
    lo,hi = [0]*5,[S]*5
    for _ in range(4):
        for i,(_,L,H) in enumerate(choices):
            j,k = i-1,(i+1)%5
            lo[j],lo[k] = max(lo[j],L[0]),max(lo[k],L[2])
            hi[j],hi[k] = min(hi[j],H[0]),min(hi[k],H[2])
            lo[j],lo[k] = max(lo[j],S-hi[k]-H[1]),max(lo[k],S-hi[j]-H[1])
            hi[j],hi[k] = min(hi[j],S-lo[k]-L[1]),min(hi[k],S-lo[j]-L[1])
            if lo[j]>hi[j] or lo[k]>hi[k]:
                return False
        for i in I:
            j,k = i-2,(i+2)%5
            lo[i] = max(lo[i], (S-hi[j])*(S-hi[k])//S)
            hi[i] = min(hi[i], ((S-lo[j])*(S-lo[k])+S-1)//S)
            if lo[i]>hi[i]:
                return False
    return True


def patterns(b):
    for edges in product(range(3),repeat=5):
        if any(v[i:]+v[:i]<edges for v in (edges,edges[::-1]) for i in I):
            continue
        e = tuple(int(z==1) for z in edges)
        f = tuple(int(z==2) for z in edges)
        for total in product((1,2),repeat=5):
            for r in product(*(range(e[i-1]+e[i],total[i]+1-f[i-1]-f[i]) for i in I)):
                s = tuple(x-y for x,y in zip(total,r))
                if sum(r)-sum(e)>b or sum(s)-sum(f)>11-b:
                    continue
                yield r,s,e,f


def check():
    for b in (3,4,5):
        cases = tests = 0
        remain = Counter()
        for r,s,e,f in patterns(b):
            cases += 1
            def data(rays,edges,i):
                return rays[i],rays[i-2],rays[(i+2)%5],edges[(i+2)%5]
            local = [both(b,data(r,e,i),data(s,f,i)) for i in I]
            for choices in product(*local):
                # The two occurrences of each pair row must agree.
                if any(choices[i][0][2]!=choices[(i+2)%5][0][0] for i in I):
                    continue
                tests += 1
                if possible(choices):
                    side = choices[0][0][0]
                    assert side in (-1,1)
                    assert all(row==(side,-side,side) for row,L,H in choices)
                    assert all(r if side==1 else s)
                    pair_bases = b if side==1 else 11-b
                    assert pair_bases<=6
                    remain[pair_bases] += 1
        print(b,cases,tests,sorted(remain.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
