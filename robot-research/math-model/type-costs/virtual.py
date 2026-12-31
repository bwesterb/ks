"""Two forced terminals in ten real bases. Integer checks for 057d."""
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'winner-backup'))
from enclosures import S, I, interval, sqrt, cos, sin, asin, f, pi
from pressure import A, U

UNIT = 10**7
B = 26240
P0 = 491120
P1 = 606210
LOW = 1/sqrt(3)
Q = 1/sqrt(2)
MID = cos(pi/8)/sqrt(1+cos(pi/8)**2)

# Positive and negative half cutoffs in units of 1/10000.
CUT = (
    ((6831,5774),(6957,6547),(7005,6786),(7028,6892),
     (7041,6947),(7049,6981)),
    ((6478,5774),(6688,6290),(6831,6547),(6957,6694))
)


def pos(x):
    return I(max(0,x.lo),max(0,x.hi))


def atan(x):
    return asin(x/sqrt(1+x*x))


def H(q,t):
    r = sqrt(pos(1-(1+q*q)*t*t))
    return (atan(r/q)-t*atan(r/(q*t)))/pi


def side(r,m,t,q):
    """Twice a half contribution, with cutoff t."""
    assert LOW.hi <= t.lo and t.hi <= Q.hi
    u = t
    if r == 2 and t.hi > MID.lo:
        assert t.lo >= MID.hi
        u = MID
    a = r*(u-LOW-4*(H(1,LOW)-H(1,u)))+(t-u)
    return a+2*m*H(1,t)+2*H(q,t)


def up(x):
    return -(-x.hi*UNIT//S)


def first():
    for r in (1,2):
        bounds = []
        for m in range(5):
            if m == 4:
                # All m >= 4, pay for every win below 1/sqrt(2).
                a = b = Q
            else:
                x,y = CUT[r-1][m]
                a,b = interval(x)/10000, interval(y)/10000
            cap = max(up((side(r,m,a,q)+side(r,m,b,1/q))/2)
                      for q in (Q,interval(1)))
            assert cap <= (P0+B*m if r==1 else P1+3*B*m)
            bounds.append(cap)
        print('Raw terminal',r,bounds)


def partitions(w,low=1):
    if not w:
        yield ()
    for k in range(low,w+1):
        for tail in partitions(w-k,k):
            yield (k+1,)+tail


def groups(rs):
    for r,group in groupby(rs):
        rows = [(r,b,c) for b in range(r+1) for c in range(r+1-b)
                if b+2*c < len(rs)]
        yield combinations_with_replacement(rows,len(list(group)))


def profiles(n):
    for rs in partitions(30-n):
        h = len(rs)
        for parts in product(*groups(rs)):
            rays = sum(parts,())
            sb = sum(b for r,b,c in rays)
            sc = sum(c for r,b,c in rays)
            if sb%2 or sc%3:
                continue
            a,b,c = sum(rs)-sb-sc, sb//2,sc//3
            if a+b+c > 10 or any(i>b or j>c or r-i-j>a for r,i,j in rays):
                continue
            if sum((i+2*j)**2 for r,i,j in rays) > h*(h-1)+6*c:
                continue
            for d in range(3):
                if rays.count((2,0,0))>=d:
                    yield rays,d


@lru_cache(None)
def price(r,b,c):
    z = b+2*c
    j = 2 if c else int(b>0)
    return max(U(r,z,j,m)-B*((2*r-1)*m+r*(r-1)+(2*r-3)*z)
               for m in range(11-r))


def coarse(n,rays,d):
    assert all(v==(2,0,0) for v in rays[:d])
    return (90*B+(n-len(rays)-2+d)*2*(A-B) +
            sum(price(*v) for v in rays[d:]) + (2-d)*P0+d*(P1-2*B))


STAR = ((2,0,1),)*3
PATH = ((2,1,0),(2,1,0),(2,2,0))


def count():
    remain = []
    for n in range(23,28):
        values = []
        for rays,d in profiles(n):
            x = coarse(n,rays,d)
            values.append(x)
            if x>=UNIT:
                print('Remaining',n,d,rays,x)
                remain.append((n,d,rays))
        print('Profiles',n,len(values),max(values))
    assert sorted(remain)==[(27,0,STAR),(27,0,PATH)]


# Upper ordinary mass plus twice the angular corrections, ordinary
# private blockers only. Entry zero needs no comparison.
DOUBLE = (0,151000,287000,361000,425000,477000)


def twice():
    n = 240
    step = pi/(2*n)
    assert ((7*UNIT + 15*(5*318000+72000))*step**2).hi <= 120*40*S
    value,edge,turn = [],[],[]
    for i in range(n+1):
        t = i*step
        v = min(i,n-i)*step
        X = cos(2*v)**2
        D = pos(1-sqrt(2)*sin(v)/cos(v))
        J = (-77+210*X+35*X**2)/64
        edge.append(UNIT*f(t).hi)
        value.append((36000*D+6000*J).hi)
        turn.append(36000*pos(1-2*sin(t)).lo)
    q = [0]
    best = [edge[i]+value[i] for i in range(n+1)]
    for m in range(1,len(DOUBLE)):
        if m>1:
            best = [value[i]+max(best[j]+edge[i-j] for j in range(i+1))
                    for i in range(n+1)]
        q.append(max(best[i]+edge[n-i] for i in range(n+1))-UNIT*S//3)
    single = [edge[i]+edge[n-i]+value[i]-UNIT*S//3 for i in range(n+1)]
    pair = max(single[i]+single[j]-turn[abs(i-j)]
               for i in range(n+1) for j in range(i+1))
    for m in range(1,len(DOUBLE)):
        z = max(q[i]+q[m-i] for i in range(m+1) if m!=2 or i!=1)
        if m==2:
            z = max(z,pair)
        cap = -(-z//S)+40
        print('Double',m,cap)
        assert cap<=DOUBLE[m]


PRIVATE = (0,152100,289300,339700,390100,436115,488230)
SLOPE = 50400
BASE = 289300-2*SLOPE
TERMINAL = 532000-2*SLOPE


def second():
    split = interval(19)/20
    t = interval(654)/1000
    free = up((side(1,0,t,split)+side(1,0,t,1/split))/2)
    for m,R in enumerate(DOUBLE):
        a = interval(CUT[0][m][0])/10000
        x = max(up(side(1,m,a,q)/2+H(1/q,LOW)) for q in (Q,split))
        cap = max(x+R//2,free+PRIVATE[m])
        print('Corrected terminal',m,cap)
        assert R%2==0 and cap<=TERMINAL+m*SLOPE


# Costs after the transfers in 055c. Only q=0 at the centres.
CENTRE = {
    10: (197149,374400,532000,614000+3*7875,700125+4*7875),
    11: (307000,518720,600300+2*7875,692250+3*7875),
    20: (307000,469070,612000+2*7875,692250+3*7875),
}


def finish():
    assert all(c<=BASE+SLOPE*m for m,c in enumerate(PRIVATE))
    for labels,W in (((20,20,20),3),((10,10,11),2)):
        costs = [max(v-3*SLOPE*m for m,v in enumerate(CENTRE[k]))
                 for k in labels]
        cap = 78750+22*BASE+2*TERMINAL+sum(costs)+2*SLOPE*(45-3-W)
        print('Final',labels,costs,cap)
        assert cap < UNIT


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    first()
    count()
    twice()
    second()
    finish()
