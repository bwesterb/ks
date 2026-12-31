"""Generate all small sides needed for 055b. Pipe to contacts.cpp."""
from functools import lru_cache
from itertools import combinations, permutations, product
import sys
from angles import I, S, options, possible
from bases import valid

@lru_cache(None)
def both(b, left, right):
    rows = []
    first,second = options(b,*left),options(12-b,*right)
    for a,(L,H) in first.items():
        for d,(l,h) in second.items():
            if any(x and y for x,y in zip(a,d)):
                continue
            lo = tuple(map(max,L,l))
            hi = tuple(map(min,H,h))
            if any(x>y for x,y in zip(lo,hi)) or sum(hi)<S:
                continue
            rows.append((tuple(x-y for x,y in zip(a,d)),lo,hi))
    return tuple(rows)


def patterns(b):
    for edges in product(range(3),repeat=5):
        if any(v[i:]+v[:i]<edges for v in (edges,edges[::-1]) for i in I):
            continue
        e = tuple(int(z==1) for z in edges)
        f = tuple(int(z==2) for z in edges)
        for total in product((1,2,3),repeat=5):
            for r in product(*(range(e[i-1]+e[i],total[i]+1-f[i-1]-f[i]) for i in I)):
                s = tuple(x-y for x,y in zip(total,r))
                if sum(r)-sum(e)>b or sum(s)-sum(f)>12-b:
                    continue
                yield r,s,e,f


@lru_cache(None)
def survivors(local):
    for_masks = set()
    for choices in product(*local):
        if any(choices[i][0][2]!=choices[(i+2)%5][0][0] for i in I):
            continue
        if not possible(choices):
            continue
        # A value +1 means the first side permits the row,
        # -1 the second side, and 0 neither.
        single = tuple(o[1] for o,l,h in choices)
        pairs = tuple(o[0] for o,l,h in choices[1:]+choices[:1])
        if 1 not in single:
            continue
        mask = sum(1<<j for j,t in enumerate(single+pairs) if t!=1)
        for_masks.add((mask,-1 in single))
    return tuple(for_masks)


def canonical(r,e,F):
    return min((tuple(r[(i+j*d)%5] for j in I),
                tuple(e[(i+j*d-(d<0))%5] for j in I),
                (F&(1<<10))+sum(1<<(j+k) for j in I for k in (0,5)
                    if F>>(k+(i+j*d)%5)&1)) for i in I for d in (1,-1))


def angular(b):
    out = set()
    for r,s,e,f in patterns(b):
        def data(rays,edges,i):
            return rays[i],rays[i-2],rays[(i+2)%5],edges[(i+2)%5]
        local = []
        for i in I:
            v = both(b,data(r,e,i),data(s,f,i))
            if not v:
                break
            local.append(v)
        if len(local)!=5:
            continue
        for F,single in survivors(tuple(local)):
            if not single and (0 in s or b==6):
                continue
            out.add(canonical(r,e,F))
    return out


def three(b):
    # Test that neither the empty row nor two forbidden
    # nonempty rows violating the theorem can occur.
    masks = [1<<10]
    for i,j in combinations(range(10),2):
        if i<5<=j and i in ((j-1)%5,(j+1)%5):
            continue
        masks.append((1<<i)|(1<<j))
    out = set()
    for e in product((0,1),repeat=5):
        for r in product(*(range(e[i-1]+e[i],b+1) for i in I)):
            if sum(r)-sum(e)<=b:
                out.update(canonical(r,e,F) for F in masks)
    return out


def incidence_key(rows,n):
    # Keep C fixed, permute the bases and sort exterior incidence masks.
    b = len(rows)
    core = [sum(1<<x for x in t if x<5) for t in rows]
    V = [sum(1<<j for j,t in enumerate(rows) if x in t) for x in range(5,n)]
    A = []
    for p in permutations(range(b)):
        if any(core[p[j]]>core[p[j+1]] for j in range(b-1)):
            continue
        A.append(tuple(sorted(sum(1<<j for j,k in enumerate(p) if v>>k&1)
                              for v in V)))
    return tuple(sorted(core)),min(A)


def make(b,r,e):
    R = []
    n = 5
    for i in I:
        if e[i]:
            R.append((i,(i+1)%5,n))
            n += 1
        for _ in range(r[i]-e[i-1]-e[i]):
            R.append((i,n,n+1))
            n += 2
    if not valid(R,n):
        return
    rows = [(R,n)]
    for _ in range(b-len(R)):
        out = {}
        for RR,n in rows:
            active = [i for i in range(5,n) if sum(i in t for t in RR)<3]
            for q in range(4):
                for slots in combinations(active,q):
                    V = RR+[slots+tuple(range(n,n+3-q))]
                    if valid(V,n+3-q):
                        out[incidence_key(V,n+3-q)] = V,n+3-q
        rows = list(out.values())
    for R,n in rows:
        yield R


def run(b):
    out = three(b) if b<=3 else angular(b)
    if b==6:
        assert not out
    count = 0
    cases = {}
    for r,e,F in sorted(out):
        cases.setdefault((r,e),[]).append(F)
    for (r,e),masks in cases.items():
        for R in make(b,r,e):
            for F in masks:
                print(F,*[x for t in R for x in t])
                count += 1
    print('bases',b,'masks',len(out),'inputs',count,file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for b in range(1,7):
        run(b)
