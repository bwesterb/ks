"""Aggregate type verification for 046g. No graph data or external packages."""
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, product

from pressure import A, D, K, U, UNIT

R = 71000
BASE = {29: (28,24,18,13), 30: (30,25,20,15)}


def choose2(v):
    return v*(v-1)//2


def partitions(w, low=1):
    """Output multiplicities r in sorted order with sum(r-1)=w."""
    if not w:
        yield ()
    for k in range(low,w+1):
        for rest in partitions(w-k,k):
            yield (k+1,)+rest


def groups(rs):
    h = len(rs)
    for r, group in groupby(rs):
        choices = [(r,b,c) for b in range(r+1) for c in range(r+1-b)
                   if b+2*c<h]
        yield combinations_with_replacement(choices,len(list(group)))


def profiles(n,T):
    w = 3*T-n
    for rs in partitions(w):
        if rs[-1]==2:
            continue
        h = len(rs)
        L = w-h
        g = sum(map(choose2,rs))
        for blocks in product(*groups(rs)):
            rays = sum(blocks,())
            sb = sum(x[1] for x in rays)
            if sb%2:
                continue
            sc = sum(x[2] for x in rays)
            if sc%3:
                continue
            a,b,c = 2*w-L-sb-sc,sb//2,sc//3
            t = a+b+c
            if t>T or any(x>b or y>c or r-x-y>a for r,x,y in rays):
                continue
            if g+b+3*c+sum((r-2)*(x+2*y) for r,x,y in rays)>choose2(t):
                continue
            if sum((x+2*y)**2 for _,x,y in rays)>h*(h-1)+6*c:
                continue
            yield rays,(T-t,a,b,c),L


@lru_cache(None)
def prices(ray):
    r,b,c = ray
    z = b+2*c
    j = 2 if c else int(b>0)
    # At most 29 neighbours per ray and at least one extra if z<=1.
    costs = [(m,U(r,z,j,m)) for m in range(int(z<=1),30-2*r)]
    assert costs
    return tuple(max(u-(A+s)*m for m,u in costs) + (s*b//2 if r>2 else 0)
                 for s in (0,R))


def cheap(rays,p,E):
    x,y = map(sum,zip(*(prices(ray) for ray in rays)))
    return min(2*A*E+x,2*(A+R)*E-2*R*p+y)>=UNIT


def opposite(values):
    values = sorted(values)
    return sum(a*b for a,b in zip(values,reversed(values)))//2


def products(values,k,size):
    """Minimum estimates on pair products inside 'size' groups of k."""
    if not size:
        return 0
    q,r = divmod(sum(values),size)
    by_sums = size*choose2(q)+r*q-sum(map(choose2,values))
    by_pairs = opposite(values*(k-1))
    return max(by_sums,by_pairs)


def geometry(rays,counts):
    for low in (1,2,3):
        size = sum(counts[low:])
        # m_i is multiplicity within the retained subfamily, including 0 or 1.
        mult = [(0,r-b-c,b,c) for r,b,c in rays]
        m = [sum(v[low:]) for v in mult]
        direct = sum(map(choose2,m))
        used = direct
        for k in range(low,4):
            vals = [d-1 for d,v in zip(m,mult) for _ in range(v[k])]
            used += products(vals,k,counts[k])
        if low==3:
            used += opposite([c for _,b,c in rays for _ in range(b)])
            if (size==6 and direct>=6 and max(m)<=2 and counts[2]>=3
                    and all(not b or c for _,b,c in rays)):
                return False
        if used>choose2(size):
            return False
    return True


def label(ray):
    r,b,c = ray
    if r>2:
        return 99
    a = 2 if c else int(b>0)
    return 10*a+(b+2*c-a)


@lru_cache(None)
def pairs(tags,mode):
    """Minimum for each possible number of charged q=2 bases."""
    if len(tags)<2:
        return (0,)
    out = list(pairs(tags[1:],mode))
    if len(out)==len(tags)//2:
        out.append(10**9)
    for i in range(1,len(tags)):
        price = D[tags[0],tags[i]][0][mode]
        rest = pairs(tags[1:i]+tags[i+1:],mode)
        for k,d in enumerate(rest,1):
            out[k] = min(out[k],d+price)
    return tuple(out)


def private(rays,counts,mode):
    doubles = tuple(sorted(label(x) for x in rays for _ in range(x[1])))
    out = pairs(doubles,mode)
    keys = [()]*counts[0]+[(label(x),) for x in rays for _ in range(x[0]-x[1]-x[2])]
    for key in keys:
        choices = [0]+[d[mode] for d in D[key]]
        out = tuple(min(out[k-i]+v for i,v in enumerate(choices) if 0<=k-i<len(out))
                    for k in range(len(out)+len(choices)-1))
    return out


def shared(rays,limit):
    out = [0]
    for r,b,c in rays:
        z = b+2*c
        j = 2 if c else int(b>0)
        new = [-10**9]*(limit+1)
        for m in range(int(z<=1),min(limit+1,30-2*r)):
            price = U(r,z,j,m)
            for i,old in enumerate(out[:limit-m+1]):
                new[i+m] = max(new[i+m],old+price)
        out = new
    return out


def survivors(rays,counts,p,E):
    save = private(rays,counts,0)
    assert len(save)==p+1
    for M,U_sum in enumerate(shared(rays,2*E-p)):
        d = 2*E-M
        k,H = max(0,2*p-d),max(0,d-2*p)
        margin = A*d-129284*H+U_sum-save[k]-UNIT
        if margin>=0:
            yield M,U_sum,k,H,margin


SMALL = ((2,0,1),)+((2,1,1),)*2+((2,2,0),)*2+((3,2,0),)
LARGE = ((2,0,2),)*2+((2,1,1),)*5+((3,3,0),)*3


def last(n,T,rays,counts,E,case):
    M,U_sum,k,H,margin = case
    print('  residual',n,T,'E',E,'M',M,'k',k,'H',H,'raw surplus',margin)
    if rays==SMALL:
        assert (n,T,E,M,k,H)==(29,12,24,3,1,0)
        F = sum((b+2*c)*(122963 if r==2 else 446582) for r,b,c in rays)
        mix = private(rays,counts,1)[k]
        y = (25*K*(2*E-M)-63500*H+17*U_sum+8*(446582*M+F)
             +25*48530-17*mix-25*UNIT)
        print('  U sum',U_sum,'F',F,'D prime',mix,'mixed surplus',y)
        assert y<0
    else:
        assert rays==LARGE
        assert (n,T,E,M,k,H)==(29,14,15,0,8,0)
        assert margin==9282
        # The relaxed minimum saved zero at each selected high-high pair.
        # If at least one such pair is selected, improve just that term.
        assert margin<54000
        # Otherwise lower-bound the cost by choosing eight from the
        # loose bases and the non-high-high pairs alone.
        assert counts==(4,0,7,3)
        base = private(rays,counts,0)[k]
        nonhh = min(D[21,21][0][0],D[21,99][0][0])
        loose = private((),counts,0)
        assert min(cost+(k-a)*nonhh for a,cost in enumerate(loose[:k+1]))>base+margin
        print('  U sum',U_sum,'original D',base,'one improvement suffices')


def run():
    residual = []
    for n in (29,30):
        for T in (11,12,13,14):
            all_count = few = shapes = 0
            for rays,counts,L in profiles(n,T):
                all_count += 1
                E = BASE[n][T-11]+L-1
                p = 2*n-3*T+L
                if not cheap(rays,p,E):
                    continue
                few += 1
                if not geometry(rays,counts):
                    continue
                shapes += 1
                for case in survivors(rays,counts,p,E):
                    residual.append((n,T,rays,counts,E,case))
            print(n,T,all_count,few,shapes,flush=True)
    for args in residual:
        last(*args)
    assert len(residual)==2


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
