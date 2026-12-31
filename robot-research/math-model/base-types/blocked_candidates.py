"""Directed angular and degree checks in 056r. Standard Python 3."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'winner-backup'))
import pressure
from enclosures import S, cos, sqrt, pi

A, UNIT, REBATE = 155524, 10**7, 57000
JOINT = (490000, 550000, 590000, 630000)


def marker_bound(n=512):
    c = [cos(pi*i/(4*n)) for i in range(2*n+1)]
    u = [sqrt(3*x*x-1) for x in c[:n+1]]
    h = [v/(sqrt(3)*x) for v,x in zip(u,c)]
    gap = [(x-y).hi for x,y in zip(h,h[1:])]
    width = [min(i+1,n-i) for i in range(n)]
    sine = [max(0,x.lo) for x in reversed(c)]
    assert sine == sorted(sine) and sine[1] > 0
    out = [0]
    for j,b in enumerate(c[1:],1):
        a,d = max(0,b.lo),sine[j]
        # An upper grid point for the positive part of the arcsine.
        # When both endpoints are above the final node use the angular cap.
        q = [bisect_left(sine,(x.hi*S-v.lo*a+d-1)//d)
             for x,v in zip(c,u)]
        val = sum(min(m,max(v,w))*g for m,v,w,g in zip(width,q,q[1:],gap))
        out.append(-(-UNIT*val//(4*n*S)))
    bound = max(out[i+1]+out[2*n-i] for i in range(n))
    print('Paired marker bound', bound)
    assert bound == 131713 and bound <= 2*(122963-REBATE)


def family(n):
    if n == 29:
        for line in (ROOT / 'flat-data' / 'flat12.txt').read_text().splitlines():
            bases = [set(map(int,b.split(','))) for b in line.split()]
            yield [{j for j in range(12) if i!=j and bases[i]&bases[j]}
                   for i in range(12)]
    else:
        chk = runpy.run_path(str(ROOT / 'flat-data' / 'check.py'))
        for graph in chk['graphs'](12,6):
            h = []
            for block in graph:
                off = len(h)
                for neighbors in block:
                    h.append({off+i for i in chk['bits'](neighbors)})
            yield h


def data(h):
    tags, codes = [], []
    for i,neighbors in enumerate(h):
        local = []
        for j in neighbors:
            a,b = sorted((len(h[i])-1,len(h[j])-1),reverse=True)
            local.append(10*a+b)
            if i<j:
                codes.append(10*a+b)
        tags.append(tuple(sorted(local)))

    def visit(path):
        i = path[-1]
        r = int(len(path)>=5 and len(path)%2 and path[0] in h[i])
        return r+sum(visit(path+[j]) for j in h[i] if j>path[0] and j not in path)

    odd = sum(visit([i]) for i in range(12))//2
    return tuple(sorted(tags)),tuple(sorted(codes)),odd


@lru_cache(None)
def savings(keys,mode,cap):
    values = [0]
    for key in keys:
        if len(key)==3:
            continue
        prices = [0]+[v[mode] for v in pressure.D[key][:cap]]
        out = [10**9]*(len(values)+len(prices)-1)
        for i,k in enumerate(values):
            for j,g in enumerate(prices):
                out[i+j] = min(out[i+j],k+g)
        values = out
    return values


def price(code,m):
    i,j = divmod(code,10)
    return pressure.U(2,i+j,i,m)


@lru_cache(None)
def best(tags,mode,rebate):
    # State = total shared extra degree, number of shared targets,
    # number of such targets allowed to win either of two bases.
    if not tags:
        return {(0,0,0):0}
    out = {}
    t = tags[-1]
    previous = best(tags[:-1],mode,rebate)
    high,low = divmod(t,10)
    for (m,j,k),v in previous.items():
        for i in range(int(high+low<=1), min(39-m,26)):
            u = price(t,i)
            if mode==1:
                u = 17*u-(8*rebate*min(i,2) if high==2 else 0)
            key = (m+i,j,k)
            out[key] = max(out.get(key,0),v+u)
            if mode==2 and j<3 and i>0:
                key = (m+i,j+1,k+(high<2))
                out[key] = max(out.get(key,0),v+price(t,i-1))
    return out


def allowed(n,h,improved):
    keys,t,o = data(h)
    r = n-len(t)
    z = sum(b//10+b%10 for b in t)
    s0 = best(t,0,0)
    s1 = best(t,1,REBATE if improved else 0)
    s2 = best(t,2,0)
    for E in range(24,31):
        for M in range(3,2*E-r+1):
            a,d = (M,0,0),2*E-M
            if a not in s0:
                continue
            for H in range(max(0,d-2*r),d-r+1):
                D = H+2*r-d
                if D>r:
                    break
                one = A*d-129284*H+s0[a]-UNIT
                two = (25*145450*d-63500*H+s1[a]+8*(446582*M+122963*z)
                       +25*48530*o-25*UNIT)
                if one<savings(keys,0,3)[D] or two<17*savings(keys,1,3)[D]:
                    continue
                if improved and D==3 and H==0:
                    if one<savings(keys,0,2)[D] or two<17*savings(keys,1,2)[D]:
                        three = max(c+A*(d-6+j)+JOINT[k]-UNIT
                                    for (q,j,k),c in s2.items() if q==M)
                        if three<0:
                            continue
                yield E,M,H,D,one,two


def six_cycle(h):
    keys,t,o = data(h)
    assert t == (11,)*6 and o == 0
    assert sorted(map(len,h)) == [0]*6+[2]*6
    rows = [r for r in allowed(30,h,True) if r[0]==26]
    assert [r[:4] for r in rows] == [(26,6,0,2),(26,6,1,3)]
    # At total M=6, the next best shared sum requires some m=0.
    gap = 6*535000-price(11,0)-best((11,)*5,0,0)[6,0,0]
    assert gap == 136856

    q = Fraction(92,100)
    gain = q+q*q/18
    marker = 80000*gain
    raw = 120000*gain-6*(2*A+234938-535000)
    for E,M,H,D,one,two in rows:
        rem1 = one-savings(keys,0,3)[D]
        rem2 = two-17*savings(keys,1,3)[D]
        print('Cycle', M,H,D, 'residuals', rem1, Fraction(rem2,25))
        assert rem2<17*gap
        # A deficit on a non-loose base requires this much saving.
        ring_one = pressure.D[(11,11)][0][0]+savings(keys,0,3)[D-1]
        ring_two = pressure.D[(11,11)][0][1]+savings(keys,1,3)[D-1]
        assert one<ring_one or two-17*ring_two<8*marker
        # No deficits on the ring. All angular deductions available.
        assert rem2<17*raw+8*marker


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    marker_bound()
    for n in (29,30):
        graphs = list(family(n))
        before = [next(allowed(n,h,False))[0] for h in graphs]
        after = [next(allowed(n,h,True))[0] for h in graphs]
        if n==30:
            i, = [j for j,h in enumerate(graphs) if data(h)[1]==(11,)*6]
            six_cycle(graphs[i])
            assert after[i]==26
            after[i] = 27
        print(n, 'before', sorted(Counter(before).items()))
        print(n, 'after ', sorted(Counter(after).items()))
        exceptions = [j for j,v in enumerate(after) if v==min(after)]
        print('Exceptions', [data(graphs[i])[1] for i in exceptions])
        if n==29:
            assert exceptions == [0,1]
            assert [i+1 for i,(a,b) in enumerate(zip(before,after)) if b>a] == [3,14,16]
            print('29-ray bounds in file order')
            print(*after)
        else:
            assert sorted(data(graphs[i])[1] for i in exceptions) == [
                (10,20,20,20,21,22),(11,11,11,20,21,21)]
        assert len(graphs)==(53 if n==29 else 28)


if __name__ == '__main__':
    main()
