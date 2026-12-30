"""Twelve bases without a pentagon, 052e. Uses the price functions from 046f,g."""
from collections import Counter
from itertools import combinations_with_replacement, groupby, product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'winner-backup'))
from high_profiles import choose2, partitions, groups, private
from pressure import A, K, U, UNIT

T = 12


def profiles(n):
    w = 3*T-n
    for rs in partitions(w):
        if rs[-1]>3:
            continue
        h = len(rs)
        for blocks in product(*groups(rs)):
            rays = sum(blocks,())
            sb = sum(x for r,x,y in rays)
            sc = sum(y for r,x,y in rays)
            if sb%2 or sc%3:
                continue
            a,b,c = sum(rs)-sb-sc,sb//2,sc//3
            t = a+b+c
            if t>T or any(x>b or y>c or r-x-y>a for r,x,y in rays):
                continue
            # 046g, (1) and (2).
            W = b+3*c+sum((r-2)*(x+2*y) for r,x,y in rays)
            if sum(map(choose2,rs))+W>choose2(t):
                continue
            if sum((x+2*y)**2 for r,x,y in rays)>h*(h-1)+6*c:
                continue
            if rs[-1]==2 and b+c<6:
                if h>=t:
                    continue
                if sum(x+y==0 for r,x,y in rays)>t-h-int(b+c>0):
                    continue
                if sum(y==2 for r,x,y in rays)>max(0,c-1):
                    continue
            yield rays,(T-t,a,b,c),W


def degree_lists(rays):
    parts = []
    for (r,x,y),items in groupby(rays):
        z = x+2*y
        high = T-r-(5 if r<=2 else 4)-z
        parts.append(combinations_with_replacement(range(int(z<=1),high+1),len(list(items))))
    for blocks in product(*parts):
        yield sum(blocks,())


def candidates(n):
    for rays,counts,W in profiles(n):
        l,a,b,c = counts
        h,p = len(rays),n-len(rays)
        flat = max(r for r,x,y in rays)==2
        cycles = int(h==7 and b+c>=7)
        save,mix = private(rays,counts,0),private(rays,counts,1)
        F = sum((x+2*y)*(122963 if r==2 else 446582) for r,x,y in rays)
        r2 = p+sum(r*r for r,x,y in rays)
        for es in degree_lists(rays):
            M = sum(es)
            # The shared-ray lower bounds k0=z+e.
            rows = [(r,y,e,x+2*y+e) for (r,x,y),e in zip(rays,es)]
            ksum = sum((r-1)*(2*r+e) for r,y,e,k in rows)
            extra = sum((r-1)*e for r,y,e,k in rows)
            shared = sum((2*r+e)*r*r for r,y,e,k in rows)
            loss = sum(2*choose2(max(0,k-2)) for r,y,e,k in rows)
            gain = sum(k+2*r-4*(y==1) for r,y,e,k in rows if y)
            price = sum(U(r,x+2*y,2 if y else int(x>0),e)
                        for (r,x,y),e in zip(rays,es))
            for E in range((p+M+1)//2, (36*n-684)//14+1):
                d = 2*E-M
                if A*d+price<UNIT:
                    continue
                total = (3*T*T+12*T-7*r2+(2*p+d+shared)-5*(2*E+ksum)
                         +6*n-6*(E+extra)-4*W-loss+b+gain)
                if total<3*T:
                    continue
                def enough(one):
                    H = d-2*p+one
                    return (A*d-129284*H+price-save[one]>=UNIT and
                            25*K*d-63500*H+17*price+8*(446582*M+F)
                            +25*48530*cycles-17*mix[one]>=25*UNIT)
                one = max(0,2*p-d)
                if enough(one):
                    assert one==0 and not enough(1)
                    assert flat
                    yield (n,E,counts,M,sum(y==2 for r,x,y in rays)),total-3*T


def verify():
    for n in (29,30):
        result = Counter()
        slack = {}
        for case,s in candidates(n):
            result[case] += 1
            slack[case] = max(slack.get(case,0),s)
        for case in sorted(result):
            print(*case,'rows',result[case],'slack',slack[case])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
