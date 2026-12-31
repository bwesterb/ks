"""Directed arithmetic and local discharging certificate for 077b."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, sin, cos, f, fp, pi, sqrt

K = 900
tick = pi/1800
U = 1000  # one millionth, in billionths


def floor9(t):
    return t.lo * 10**9 // S


@cache
def F(i):
    return f(tick*i)


def checks():
    g2,g3 = 2*F(450),3*F(300)
    slope = g3-g2
    loss = 9-30 + 32*g2+28*g3
    loss.check("deficit",6614260,6614264)
    one = g2-slope-F(900)
    high = g3+slope-4*F(225)
    assert floor9(one) >= 6794*U
    assert floor9(4*high) >= 6794*U
    assert floor9(g2-F(100)-F(800)) >= 6794*U
    # Extra linear contribution per excess short gap.
    assert floor9(slope-F(300)+300*tick*fp(300*tick)) >= 1245*U


@cache
def trig(i):
    a = tick*i
    c,s = cos(a),sin(a)
    return s/(1+c),c/s,1/s


@cache
def triangle(a,b):
    if a <= b:
        return 0
    u,cot,_ = trig(a)
    w,_,csc = trig(b)
    d = (u-w)/(cot+csc)
    m = u-d*cot
    assert d.lo > 0
    mean = 2+2*d/3+d*d/6+(u*u+w*w+m*m+u*w+u*m+w*m)/6
    factor = (u-w)*d/(4*pi)
    result = factor/(mean*sqrt(mean))
    # Clipping at h = D. Upper bound the mass removed.
    D = (1+w*sin10)/cos10 - 1
    if D.lo < d.hi:
        small = 2+2*D+w*w
        result -= factor*((d-D)/d)**2/(small*sqrt(small))
    return max(0,floor9(result))


def arrays():
    # Entry i is a lower bound throughout [i,i+1] in tenths of degrees.
    def prices(g):
        v,m = F(g),tick*fp(g*tick)
        return [max(0,floor9(v+(i-g)*m-F(i)))
                for j in range(K) for i in [j+int(j<g)]]
    long,short = prices(450),prices(300)
    seed = [-215*U if j<220 else
            max(-215*U,min(1600*(300-j)-800,p//4+50*U))
            for j,p in enumerate(short)]
    v = [10**9]*K
    u = []
    for i in range(K):
        row = [triangle(min(i,2*j,675),max(j+1,180)) for j in range(K)]
        x = min(a-b for a,b in zip(row,seed))
        u.append(x)
        v = [min(y,a-x) for y,a in zip(v,row)]
    return ([[p+r*q for p,q in zip(long,u)] for r in range(5)],
            [[p+r*q for p,q in zip(short,v)] for r in range(5)],max(v))


def cost_functions(L,R,cap):
    @cache
    def long(u,v):
        return min(x+y for x,y in zip(L[u],reversed(L[v])))

    @cache
    def two(u,v,tiny):
        # If tiny restrict the last gap.
        last = R[v][:100 if tiny else K]
        return [min(x+y for x,y in zip(R[u][j::-1],last)) for j in range(K)]

    @cache
    def short(u,v,w,t1=False,t2=False):
        first = R[u][:100 if t1 else K]
        rest = two(v,w,t2)
        return min(x+y for l in (1,2,3) for x,y in zip(first,rest[K-l::-1]))

    @cache
    def linked(i,j,u,v,w,t1,t2):
        # Gaps 0 and 2 coincide. Gap 1 is complementary to both.
        first = R[u][:100 if t1 else K]
        rest = two(v,w,t2)
        return min(L[i][h]+first[h]+L[j][K-1-h]+rest[K-1-h-l]
                   for l in (0,1) for h in range(min(len(first),K-l)))

    @cache
    def mixed(p,x,y,extra):
        i,j,u,v,w = p
        def value(t1,t2):
            a,b = i-y*t2,j-x*t1
            q = linked(a,b,u,v,w,t1,t2) if extra else long(a,b)+short(u,v,w,t1,t2)
            return q-cap*(x*t1+y*t2)
        return min(value(s,t) for s in range(1+bool(x)) for t in range(1+bool(y)))

    @cache
    def coarse(u,tiny=False):
        return min(R[u][:100 if tiny else K])

    @cache
    def short_half(t):
        if len(t)==3:
            return short(*sorted(t))
        return 1245*U*(len(t)-3)+sum(coarse(v) for v in t)

    @cache
    def price(a,b,r,t):
        tags = ([0 if a==2 else 2]*a+[0 if b==2 else 2]*b)
        p = tuple(abs(x-v)+abs(y-v) for x,y,v in zip(t,t[1:]+t[:1],tags))
        if b==2:
            return long(*p[:2])+long(*p[2:])
        if a>=3:
            return short_half(p[:a])+short_half(p[a:])
        if b==3:
            return mixed(p,t[2],t[0],r==2)
        # A long half and at least four short gaps.
        def value(x,y):
            return (long(p[0]-y,p[1]-x)-(x+y)*cap+
                    coarse(p[2],x>0)+coarse(p[-1],y>0))
        return (1245*U*(b-3)+sum(coarse(v) for v in p[3:-1])+
                min(value(x,y) for x in {0,t[2]} for y in {0,t[0]}))
    return price


# Slots are A-long, B-long, B-mixed, B-short, C-short.
group = (4,5,5,5,6)
label = (0,0,1,2,2)


def matrix(row):
    m = [[0]*5 for _ in range(5)]
    for (i,j),v in zip(combinations(range(5),2),row):
        m[i][j],m[j][i] = v,-v
    return m


E = [matrix((0,0,473,590,0,388,567,0,0,233)),
     matrix((73,430,431,552,371,288,583,0,322,321))]
T = {(4,4,5):(-116,4),(4,4,6):(15,4),(4,5,5):(-95,4),
     (4,6,6):(96,4),(5,6,6):(30,5)}


def triangle_price(u,v,w):
    tri = tuple(sorted([u,v,w]))
    c,b = T.get(tri,(0,0))
    return c*(3*(u==b)-tri.count(b))


def rings(a,b):
    for i in range(a):
        if (a,b,i)==(2,3,1):
            yield ((0,2),(1,3))
            continue
        for y in combinations(range(1,a),i):
            for z in combinations(range(a+1,a+b),i):
                yield ((0,a),)+tuple(zip(y,z))


def check_link(a,b,price):
    typ = (4 if b==2 else 5) if a==2 else 6
    own = ((0,)*4 if b==2 else (2,1,2)+(3,)*(b-1)) if a==2 else (4,)*(a+b)
    n = a+b
    best = 10**10
    count = 0
    for pairs in rings(a,b):
        r = len(pairs)
        mates = {x for pair in pairs for x in pair}
        allowed = [(0,1,2,3,4) if i in mates else (0,1,3,4) for i in range(n)]
        def gen(ns=(),slack=29+2*r-4*n):
            if len(ns)==n:
                yield ns
            else:
                for x in allowed[len(ns)]:
                    if group[x]-4>slack:
                        break
                    yield from gen(ns+(x,),slack-group[x]+4)
        prices = [[E[i in mates][k][y] -
                   (58 if group[y]==6 and typ in (5,6) and i not in mates else 0)
                   for y in range(5)] for i,k in enumerate(own)]
        for ns in gen():
            count += 1
            q = sum(v[i] for v,i in zip(prices,ns))
            q += sum(triangle_price(typ,group[ns[i]],group[ns[j]]) for i,j in pairs)
            n6 = ns.count(4)
            q -= 58*n6*(n-ns.count(0)-1)
            raw = price(a,b,r,tuple(label[x] for x in ns))
            best = min(best,raw-U*q)
    print(a,b,count,best,flush=True)
    return best


sin10,cos10 = sin(100*tick),cos(100*tick)
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    checks()
    price = cost_functions(*arrays())
    for a in range(2,5):
        for b in range(a,7):
            h = max(a-3,0)+max(b-3,0)
            if h<=3:
                base = (-8 if b==2 else 312 if a==2 else 1529)
                assert check_link(a,b,price) >= (base+1000*h)*U

    for excess in range(4):
        for c in range(15):
            b = 28-2*c-excess
            a = 30-b-c
            if b>=0:
                value = (-8*a+312*b+1529*c+1000*excess
                         -58*c*(b+c-1))
                assert value >= 6794
    print("minimum certified gain in millionths",6794)
