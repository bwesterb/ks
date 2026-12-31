"""Directed angular and incidence checks for 057m."""
from itertools import combinations, combinations_with_replacement
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'pentagon-types'))
sys.path.insert(0,str(ROOT/'odd-holes'))
import joint as J
from three_sectors import angles
from bases_thirteen import bits,families

UNIT = 10**7
A = 155524
EXTRA = 39707


def small():
    """The two-interval version of the 055c pair estimate at overlap .17."""
    S,N = J.S,J.N
    a = isqrt(S*S//2)
    u,v = isqrt(S*S*83//117),isqrt(S*S*117//83)
    area,rows = [],[]
    for j in range(N):
        lo = (N+j)*a//N
        hi = J.ceil((N+j+1)*(a+1),N)
        length = max(0,hi-max(lo,u))+max(0,hi-max(lo,v))
        area.append(J.ceil(length*S*S,S*S+lo*lo))
        rows.append(J.slice_bound(lo,hi)[1])

    def integral(widths):
        v = total = 0
        for w,z in zip(reversed(widths),reversed(area)):
            v = max(w,v)
            total += v*z
        return J.ceil(total*UNIT*100000,S*S*314159)

    parts = list(zip(*rows))
    neg = [tuple((-b,-a) for a,b in p) for p in parts]
    one = max(integral([b-a for a,b in p]) for p in parts)
    two = 0
    for i,p in enumerate(parts):
        for q in parts[:i+1]+neg[:i+1]:
            val = integral([b-a+d-c-max(0,min(b,d)-max(a,c))
                            for (a,b),(c,d) in zip(p,q)])
            two = max(two,val)
    print('Pair',one,two)
    assert (one,two)==(387434,528899)
    return one,two


def large():
    """Two signed contacts and the sector in which the last axis wins."""
    T,N,H = 2000,2048,512
    high,low = angles(N)
    tails = [low(H,H+h)+low(H,2*H-h-1) for h in range(H//2)]
    cut = (17,20,30)
    loss = (86000,133000,A)
    assert (6*17)**2*(10000-17**2) > 10000**2
    for c,k in zip(cut[1:],loss):
        assert (420000*c)**2 <= k*k*(10000-c*c)

    S = 10**9
    values = {k:[0,0,0] for k in combinations_with_replacement(range(len(cut)),2)}
    for j in range(T):
        if 3*(j+1)**2<T*T or 3*j*j>2*T*T:
            continue
        ht = T*T-j*j
        left = low((j+1)**2,T*T-(j+1)**2)
        if 2*left>=N:
            continue
        right = N-left

        w2 = 2*high(T*T,3*ht)
        w3 = 0
        for h,a in enumerate(tails):
            z1,z2 = j*j*(H-h-1),ht*(H+h+1)
            z3,z4 = j*j*h,ht*(2*H-h)
            if z1>z2 or z3>z4:
                continue
            w3 = max(w3,high(z1,z2)+high(z3,z4)-a)
        priv = min(w2,w3)
        shared = min(w2,2*priv)

        def intervals(c):
            # Lower bound for the signed cosine cutoff at t=(j+1)/T.
            num = 100*isqrt(S*S//3)*T-(isqrt(S*S*(10000-c*c))+1)*(j+1)
            den = c*(isqrt(S*S*(T*T-(j+1)**2))+(num>=0))
            if num>=0:
                return [(left,min(right,high(num*num,den*den)))]
            return [(left,right),(max(left,low(num*num,den*den)),right)]

        I = list(map(intervals,cut))
        for (a,b),cost in values.items():
            width = sum(max(0,min(r,N-l2)-max(l,N-r2))
                        for l,r in I[a] for l2,r2 in I[b])
            for z in range(3):
                cost[z] += min(width,2*((2-z)*priv+z*shared))

    for (a,b),cost in values.items():
        for z in range(3):
            cost[z] = J.ceil(cost[z]*UNIT,4*N*T)+A+(loss[a]+loss[b])//2
        print('Sector bins',cut[a],cut[b],cost)
    caps = list(map(max,zip(*values.values())))
    assert caps==[730728,866640,1000672]
    return caps


# Centre prices, including transfers and before subtracting the slope
# as stated in 055d §3. Indices within a type are m,q.
PRICE = {
    0: [[15750],[233400,247000],[437800,449400,467500],[542820,575300],[627600]],
    10:[[197149],[374400,396000],[531350,562400],[596000]],
    11:[[307000],[517900,538500],[589900]],
    20:[[307000],[468250,470000],[601480]],
    21:[[459000],[597400]],
    22:[[650000]],
}


def cost(h,t):
    b = sum(divmod(t,10))
    return max(v-44920*(b+3*m+q)+2860*(h-1)*(b+m+q<=2)
               for m,row in enumerate(PRICE[t]) for q,v in enumerate(row))


def worst(X,caps):
    h = len(X)
    d = [sum(m>>i&1 for m in X) for i in range(10)]
    types = [10*max(d[i]-1 for i in bits(m))+min(d[i]-1 for i in bits(m))
             for m in X]

    def clean(mask):
        if any(x&mask==x for x in X):
            return False
        return all(sum(bool(x&mask) for x in X if x>>i&1)<3
                   for i in range(10) if not mask>>i&1)

    size = max(mask.bit_count() for mask in range(1024) if clean(mask))
    missing = 4 if size>=8 else 2 if size==7 else 0
    need = -98150+488280*h-sum(cost(h,t) for t in types)
    margins = []
    for z in range(3):
        for Y in combinations(X,z):
            if z==2 and any(all(x&y for y in Y) for x in X):
                continue
            available = sum(t==0 and x not in Y for t,x in zip(types,X))
            u = missing
            if h==3 and types.count(0)==3 and z==2:
                u = max(u,3)
            for e in range(min(2,available)+1):
                margins.append((need+73990*u-caps[e,z],e,z,u))
    return min(margins),sorted(types)


def run():
    one,two = small()
    upper = large()
    caps = {}
    for e in range(3):
        for z in range(3):
            x = 2*one+J.ceil((2*min(e,1)+z)*(two-one),2)
            caps[e,z] = max(x,upper[z]+e*EXTRA)
        print('Joint caps',e,[caps[e,z] for z in range(3)])

    for h in range(3,8):
        out = [worst(X,caps) for X in families(30-h,10,2,5)]
        print('Centres',h,'profiles',len(out),'worst',min(out))
        assert len(out)==(4,7,14,26,45)[h-3]
        assert min(out)[0][0]>0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
