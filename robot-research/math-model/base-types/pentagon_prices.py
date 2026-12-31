"""Directed inputs for the pentagon check in 056t. Standard Python 3."""
from io import StringIO
from itertools import combinations
from math import isqrt
import subprocess
import sys

from blocked_candidates import (A, JOINT, UNIT, allowed, data, family,
                                pressure, price, savings)
from enclosures import S, cos, sqrt, pi

D = 10**9
ODD = 80500


def odd_bound(n=256):
    """Bound the mixed-area expression on the squares meeting t0 >= all ti."""
    def root(x):
        return isqrt(max(0,x*D))

    r2 = root(2*D)
    spectral = root(5*(root(5*D)+1))+1
    bound = 0
    for i in range(n//3,n):
        for j in range(i+1):
            a,A0 = i*D//n, ((i+1)*D+n-1)//n
            b,B0 = j*D//n, ((j+1)*D+n-1)//n
            x,y = b*(D-A0), B0*(D-a)
            u,v = a*(D-B0), A0*(D-b)
            lo = [a,b,D*x//(D*A0+x),(D-A0)*(D-B0)//D,D*u//(D*B0+u)]
            hi = [A0,B0,D*y//(D*a+y)+1,(D-a)*(D-b)//D+1,D*v//(D*b+v)+1]
            if max(lo)>A0:
                continue
            R = min(spectral,root(5*D+2*sum(root(t)+1 for t in hi))+1)
            total = sum(root(D-t)+root(lo[q-1]*(D-t)//D) for q,t in enumerate(hi))
            c = R//5+1
            r = root(D-c*c//D-1)
            assert c<=7*D//10 and r>7*D//10 and total>0
            assert r*r <= D*D-c*c <= (r+2)**2 and (r2+1)*c>r*D
            value = 5*(r+2)*((r2+1)*c-r*D)//(D*c+r2*r)+1
            bound = max(bound,UNIT*value*value*R*100000//(4*314159*total*D*D)+1)
    print('Odd-cycle upper bound',bound,flush=True)
    assert bound == 80486 and bound<=ODD


def layout(case):
    leaves = (4,0) if case==1 else (0,2)
    slots = [[i,(i+1)%5] for i in range(5)]
    for x,i in enumerate(leaves,5):
        slots[i].append(x)
        slots.append([x])
    slots.extend([] for _ in range(5))
    codes = []
    for i in range(7):
        b,a = sorted(len(t)-1 for t in slots if i in t)
        codes.append(10*a+b)
    return slots,tuple(codes)


def splits(k,total):
    if k==1:
        yield (total,)
        return
    for i in range(total+1):
        for rest in splits(k-1,total-i):
            yield (i,)+rest


def angles(codes,moves,requests):
    """Coefficients of [s G - r]_+ for the five ring centres."""
    slopes,debits = [],[]
    for t,m,q in zip(codes[:5],moves,requests):
        j = t%10
        if t==11:
            s = 2 if m<=1 else 0
            r = 2*A+234938-535000 if m==1 else 0
        else:
            assert t in (21,22)
            s = 2+j if j+m<=2 else 2
            r = 0
        slopes.append(30000*(2-q)*s)
        debits.append((2-q)*r//2)
    return tuple(slopes+debits)


def charges(slots,codes,moves):
    """Candidate deductions excluding the chain and the odd-cycle term."""
    weights = [40000*(t//10+t%10) for t in codes]
    saving = 0
    for i,(t,m) in enumerate(zip(codes,moves)):
        if t<20:
            continue
        full = next(u for u in slots[:5] if len(u)==3 and i in u)
        cap = min(m,2)
        rebate,retention = (63800,12000) if t%10+m<=2 else (61000,0)
        saving += cap*rebate
        for z in full:
            if z!=i:
                weights[z] -= (40000-retention)*cap//2
    assert min(weights)>=0
    return tuple(weights[:5]),saving


def choices(slots,keys,delta):
    """Distribute the deficits with at most two at each base."""
    if not delta:
        yield 0,0,(0,)*7
        return
    if not slots:
        return
    opts = ((0,0),)+pressure.D.get(keys[0],())[:2]
    assert len(opts)==1+min(2,3-len(slots[0]))
    for i,(x,y) in enumerate(opts):
        if i>delta:
            break
        for p,q,inc in choices(slots[1:],keys[1:],delta-i):
            out = list(inc)
            if i:
                for j in slots[0]:
                    out[j] += 1
            yield x+p,y+q,tuple(out)


def targets(slots,codes,moves,d):
    """A loose base with three deficits. Delete it and price its targets."""
    for j in range(4):
        for who in combinations(range(7),j):
            if any(not moves[i] for i in who):
                continue
            if any(len(set(who)&set(s))>1 for s in slots):
                continue
            new = tuple(m-(i in who) for i,m in enumerate(moves))
            cost = sum(price(t,m) for t,m in zip(codes,new))
            k = sum(codes[i]<20 for i in who)
            residual = cost+A*(d-6+j)+JOINT[k]-UNIT
            if residual>=0:
                yield (residual,-1)+angles(codes,new,[0]*7)+(0,)*5


def generate(case):
    slots,codes = layout(case)
    keys = tuple(tuple(sorted(codes[i] for i in row)) for row in slots)
    z = sum(t//10+t%10 for t in codes)
    h = [{i for i,t in enumerate(slots) if j!=i and set(r)&set(t)}
         for j,r in enumerate(slots)]
    assert data(h)==(tuple(sorted(keys)),tuple(sorted(codes)),1)
    assert data(h)==data(list(family(29))[case-1])
    rows = set()
    for E,M,H,delta,_,_ in allowed(29,h,True):
        if E!=24:
            break
        d = 48-M
        pool = set(choices(slots,keys,delta))
        for moves in splits(7,M):
            total = sum(price(t,m) for t,m in zip(codes,moves))
            raw = A*d-129284*H+total-UNIT
            mixed = (25*145450*d-63500*H+17*total
                     +8*(446582*M+122963*z+ODD)-25*UNIT)
            if raw<0 or mixed<0:
                continue
            weights,rebate = charges(slots,codes,moves)
            for one,two,q in pool:
                a = raw-one
                b = mixed-17*two-8*rebate
                if a>=0 and b>=0:
                    rows.add((a,b)+angles(codes,moves,q)+weights)
            if delta>=3 and raw>=savings(keys,0,3)[delta]:
                rows.update(targets(slots,codes,moves,d))
    special = sum(row[1]<0 for row in rows)
    print('Case',case,codes,'rows',len(rows),'deletions',special,flush=True)
    assert (len(rows),special)==((410,1) if case==1 else (126,0))
    return sorted(rows)


def samples(out,n=2048):
    def lo(x):
        return x.lo*D//S

    def hi(x):
        return -(-x.hi*D//S)

    c = [cos(pi*i/(4*n)) for i in range(2*n+1)]
    u = [sqrt(3*x*x-1) for x in c[:n+1]]
    h = [v/(sqrt(3)*x) for v,x in zip(u,c)]
    print(n,file=out)
    for x in c:
        print(max(0,lo(x)),min(D,hi(x)),max(0,lo(x*x)),min(D,hi(x*x)),file=out)
    for i in range(n+1):
        g = h[i]-h[i+1] if i<n else h[i]-h[i]
        print(lo(u[i]),max(0,lo(g)),hi(g),file=out)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('Run python3 -B pentagon_prices.py /path/to/compiled/checker')
    odd_bound()
    stream = StringIO()
    samples(stream)
    for case in (1,2):
        rows = generate(case)
        print(case,len(rows),file=stream)
        for row in rows:
            print(*row,file=stream)
    subprocess.run([sys.argv[1]],input=stream.getvalue(),text=True,check=True)
