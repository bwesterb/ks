"""Two forced terminals in ten bases. Check incidence bounds for 055c."""
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'odd-holes'))
sys.path.insert(0,str(ROOT/'winner-backup'))
from bases_thirteen import families, bits
from pressure import U, V

# Units 10^-7. Half of the caps checked by joint.py.
PAIR = (0,335000,420000,560000)+5*(580000,)
PRIVATE = (0,152100,289300,342000,390100,436115,488230)

# Index by shared-mate counts in the two bases (larger first), m, q.
# Include transfers at k<=3. At k>=4 still add the unboosted surcharge.
CENTRE = {
    (0,0): ((15750,),(233400,247000),(437800,449400,467500),
            (543800,581500,597250),(640000,655750),(708000,)),
    (1,0): ((197149,),(374400,396000),(532000,565500,581250),
            (614000,629750),(700125,)),
    (1,1): ((307000,),(518720,540140),(600300,616050),(692250,)),
    (2,0): ((307000,),(469070,471640),(612000,627750),(692250,)),
    (2,1): ((459000,),(605000,620750),(684375,)),
    (2,2): ((650000,),(676500,))
}


def marked(n):
    for shared in families(n,10,8,5):
        used = 0
        for s in shared:
            used |= s
        options = [s for s in shared if not any(t&s for t in shared if t!=s)]
        options += [1<<i for i in bits(1023^used)]
        seen = set()
        for x,y in combinations(options,2):
            key = tuple(sorted((x.bit_count(),y.bit_count())))
            if key not in seen:
                seen.add(key)
                yield shared,x,y


def optimise(n,shared,x,y,tangent):
    # Number terminals first. Each incidence mask gives one ray.
    masks = [x,y]+[s for s in shared if s!=x and s!=y]
    bases = []
    for i in range(10):
        row = [j for j,s in enumerate(masks) if s>>i&1]
        while len(row)<3:
            row.append(len(masks))
            masks.append(1<<i)
        bases.append(row)
    assert len(masks)==n
    rs = [s.bit_count() for s in masks]
    H = sum(r*(r-1)//2 for r in rs)
    W = sum((rs[i]-1)*(rs[j]-1) for b in bases for i,j in combinations(b,2))
    K = 2*(45-H-W)
    if K<0:
        return 0
    dp = [0]+[-10**9]*K
    for v,r in enumerate(rs):
        mates = [[w for w in b if w!=v] for b in bases if v in b]
        counts = tuple(sorted((sum(rs[w]>1 for w in row) for row in mates),
                              reverse=True))
        z = sum(counts)
        base_cost = sum(rs[w]-1 for row in mates for w in row)
        limit = 7-r-(v<2)-base_cost
        if limit<0:
            return 0
        opts = []
        for m in range(limit+1):
            if not tangent:
                price = V(m) if r==1 else U(r,z,max(counts),m)
                opts.append(((2*r-1)*m,price))
            elif r==1:
                opts.append((m,PRIVATE[m]))
            else:
                assert r==2
                for q in range(min(m,limit-m)+1):
                    if v<2 and q:
                        continue
                    k = z+m+q
                    price = CENTRE[counts][m][q]+7875*(m-q)*(k>=4)
                    opts.append((3*m+q,price))
        dp = [max((dp[i-d]+price for d,price in opts if d<=i),default=-10**9)
              for i in range(K+1)]
    penalty = PAIR[rs[0]]+PAIR[rs[1]]
    if tangent:
        return penalty+78750+max(v+16000*((K-i)//2) for i,v in enumerate(dp))
    return penalty+max(dp)


def run():
    for n in range(23,27):
        cases = tests = 0
        worst = 0
        for shared,x,y in marked(n):
            cases += 1
            ub = optimise(n,shared,x,y,False)
            if ub>=10**7:
                tests += 1
                assert max(s.bit_count() for s in shared)==2
                ub = optimise(n,shared,x,y,True)
            worst = max(worst,ub)
            assert ub<10**7
        print(n,cases,tests,worst)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
