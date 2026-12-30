"""Dyadic interval checks and total charges for 043. Standard Python."""
from collections import defaultdict
from itertools import product

D = 1 << 28
WANT = {
    # (arrows, WW, omitted WW ends) -> lower bound in millionths
    (1,1,0): 5500,
    (1,2,0): 32400,
    (1,2,1): 10100,
    (0,3,0): 95000,
    (0,3,1): 42000,
    (0,3,2): 13000,
}


def complement(x):
    return D-x[1], D-x[0]


def mul(x,y):
    return x[0]*y[0]//D, -(-x[1]*y[1]//D)


def quotient(x,y):
    if y[1]==0:
        return 0,D
    return min(D,D*x[0]//y[1]), min(D,-(-D*x[1]//y[0])) if y[0] else D


def square(x,b):
    # Lower bound on (x-b/1000)^2 times 10^6 * D^2.
    return max(0,1000*x[0]-b*D,b*D-1000*x[1])**2


def test(a,b,count,omissions,bound,depth=0):
    u,v=complement(a),complement(b)
    arrow=0
    if count==1:
        arrow=square(mul(u,v),413)
        pairs=[(a,b)]
    elif count==2:
        if a[0]+b[0] > D:
            return 1,depth
        arrow=square((max(0,D-a[1]-b[1]),D-a[0]-b[0]),413)
        pairs=[(a,quotient(b,u)), (b,quotient(a,v))]
    else:
        z,t=mul(u,b),mul(v,a)
        pairs=[(a,b), (z,quotient(a,complement(z))), (t,quotient(b,complement(t)))]
    score=arrow+sum(square(x,438)
                    for omit,pair in zip(omissions,pairs)
                    for i,x in enumerate(pair,1) if i!=omit)
    if score>=bound*D*D:
        return 1,depth
    assert depth < 28, (a,b,count,omissions,bound)
    x,y=sum(a)//2,sum(b)//2
    children=[test(A,B,count,omissions,bound,depth+1)
              for A in [(a[0],x),(x,a[1])]
              for B in [(b[0],y),(y,b[1])]]
    return sum(k for k,d in children),max(d for k,d in children)


def check_projection():
    for key,bound in WANT.items():
        arrow,m,h=key
        assert (arrow,m) in [(1,1),(1,2),(0,3)]
        cells=[test((0,D),(0,D),m,s,bound) for s in product(range(3),repeat=m)
               if sum(bool(t) for t in s)==h]
        print(key, 'lower',bound,'leaf boxes',sum(k for k,d in cells),
              'depth',max(d for k,d in cells))


def charges():
    # Cost of each bow-tie pair configuration, in millionths of squared error.
    prices=defaultdict(int,WANT)
    choices=[(u,v,h,prices[u,v,h]) for u in (0,1)
             for v in range(4-u) for h in range(v+1)]
    costs={(0,0,0):0}
    for _ in range(6):
        nxt={}
        for (i,j,k),total in costs.items():
            for u,v,h,z in choices:
                key=i+u,j+v,k+h
                amount=total+z
                nxt[key]=min(nxt.get(key,amount),amount)
        costs=nxt
    return costs


# Shares in units 10^(-8), as checked by angular.cpp.
A,B = 1555240,262400
L = 2462420
W,S,P = 1312090,2155910,1507310
C2,C2M,C3,C3M = 3972300,5096000,4497330,5682100


def tally(t,j,p,b):
    d=12-t-2*j-b
    center=4*C3 if not t else 3*C3+C2 if not j else 2*C3+C3M+C2M
    return center+18*A+32*W+(6+t-p)*B+p*(P-W)+b*(L-A)+d*(S-W)


def totals():
    cost=charges()
    for t,j in [(0,0),(1,0),(1,1)]:
        row=[]
        for p in range(7+t):
            values=[]
            for a in range(4):
                for b in range(13-t-2*j):
                    if b>p+2*a-t:
                        continue
                    u=tally(t,j,p,b)
                    if not t:
                        possible=[x for (c,v,h),x in cost.items()
                                  if c==12-b and v==p+a+b-2 and h<=2*p]
                        if not possible:
                            continue
                        u-=2*min(possible)
                    values.append(u)
            row.append(max(values))
        print((t,j),row)
        assert max(row)<10**8


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_projection()
    totals()
