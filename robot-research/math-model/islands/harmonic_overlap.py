"""Integer and rational checks for note 039. No external dependencies."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt, lcm

L = (4,6,8,10,14,18,20,22,26,30)
U, V = F(7491540000,10**12), F(234317695095,10**12)
A = [F(a,10**12) for a in (
    3515530576,19188450497,487398371,6932419020,3415670963,
    1794448789,12227960,832489689,294464270,61737654)]
B = {
    10: (4202,-5208,(-44569671,-6366682,18680156,14231602,-5112555,
                     1465864,-263701,-1466337,989299,-284826)),
    11: (6048,-7700,(-65111466,-10821042,25257888,19724184,-7175220,
                     1970396,-411258,-2194542,1354129,-397889)),
    12: (7412,-9590,(-80416186,-14320213,29944602,23706137,-8671237,
                     2381187,-505354,-2705930,1645758,-458769)),
    13: (9113,-12032,(-99712849,-19041014,35476414,28534873,-10509255,
                      2926365,-569369,-3287080,1990580,-540719)),
}
S = 10**36
M = 2**40
RT2 = isqrt(2*S*S)

@lru_cache(None)
def cos_bounds(k):
    """Integer bounds for S*cos(pi*k/M)."""
    assert 0 <= k <= M
    if not k:
        return S,S
    if 2*k == M:
        return 0,0
    if 2*k > M:
        a,b = cos_bounds(M-k)
        return -b,-a
    a,b = cos_bounds(2*k)
    return isqrt((S+a)*S//2), isqrt((S+b)*S//2)+1

def acos_bounds(x,y):
    """Integer bounds for M*acos(sqrt(x/y))/pi."""
    assert 0 <= x <= y and y > 0
    lo,hi = 0,M//2
    while hi-lo > 1:
        k = (lo+hi)//2
        a,b = cos_bounds(k)
        assert 0 <= a <= b
        if a*a*y >= S*S*x:
            lo = k
        elif b*b*y <= S*S*x:
            hi = k
        else:
            assert cos_bounds(k-1)[0]**2*y >= S*S*x
            assert cos_bounds(k+1)[1]**2*y <= S*S*x
            return k-1,k+1
    return lo,hi

@lru_cache(None)
def lens(i,m):
    """Integer bounds for S*M times the lens share at c=i/m."""
    a,b = acos_bounds(m-i,m)
    u,v = acos_bounds(m-i,m+i)
    return 2*a*S-(RT2+1)*v,2*b*S-RT2*u

def poly(weights, squared, constant=0, linear=0):
    """Power coefficients for constant + linear*c^2 + sum w_l P_l(c).
    The argument is c^2 if squared, c otherwise.
    """
    step = 2 if squared else 1
    n = max(L)//step
    p = [F(0)]*(n+1)
    p[0] += constant
    p[2//step] += linear
    for degree,w in zip(L,weights,strict=True):
        assert degree%2 == 0
        for j in range(degree//2+1):
            p[(degree-2*j)//step] += w*F((-1)**j*comb(degree,j)*comb(2*degree-2*j,degree),2**degree)
    return p

def controls(p):
    n = len(p)-1
    controls = [sum(p[j]*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)]
    den = lcm(*(x.denominator for x in controls))
    return tuple(int(x*den) for x in controls), den

def bernstein(*args):
    return controls(poly(*args))

def split(z):
    """Halve a Bernstein polynomial. Multiply both denominators by 2^n."""
    n = len(z)-1
    left,right = [z[0]<<n],[z[-1]<<n]
    for m in range(n-1,-1,-1):
        z = tuple(a+b for a,b in zip(z,z[1:]))
        left.append(z[0]<<m)
        right.append(z[-1]<<m)
    return tuple(left),tuple(reversed(right))

def certify_lens(z,den,i=0,m=1):
    """The preceding secant, extrapolated rightwards, is a lower bound."""
    n = len(z)-1
    a = lens(i,m)[0] if i else 0
    slope = a-lens(i-1,m)[1] if i else 0
    if all(t*S*M*n <= (a*n+j*slope)*den for j,t in enumerate(z)):
        return 1
    assert m < 2**24,(i,m)
    p,q = split(z)
    return certify_lens(p,den<<n,2*i,2*m) + certify_lens(q,den<<n,2*i+1,2*m)

def triangle(x,y,z,den,bound,depth=0):
    """Check all barycentric controls, or split into four subtriangles."""
    n = len(x)-1
    if all((x[i]+y[j]+z[n-i-j])*10**6 >= bound*den
           for i in range(n+1) for j in range(n+1-i)):
        return 1
    assert depth < 22
    a,b = split(x)
    c,d = split(y)
    e,f = split(z)
    return sum(triangle(p,q,r,den<<n,bound,depth+1) for p,q,r in
               [(b,c,e),(a,d,e),(a,c,f),(a[::-1],c[::-1],e[::-1])])

def floor_scaled(x,n=10**6):
    return int(x*n)

def derivative(p):
    return [i*q for i,q in enumerate(p) if i]

def multiply(p,q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q):
            out[i+j] += c*d
    return out

def evaluate(p,x):
    return sum(c*x**i for i,c in enumerate(p))

def certify_positive(z,depth=0):
    if min(z) >= 0:
        return 1
    assert depth < 24
    return sum(certify_positive(y,depth+1) for y in split(z))

def transform(p,a,b):
    # Return coefficients of p(a+b*x).
    return [b**i*sum(p[j]*a**(j-i)*comb(j,i) for j in range(i,len(p))) for i in range(len(p))]

def reach(p,C):
    # K is the even polynomial p. Verify
    # C*(K(1)-K)^2 >= 2*(K(1)-K) - (1-z^2) K'(z)^2 / K'(1).
    g = derivative(p)
    k = sum(g)
    assert k > 0
    diff = [-v for v in p]
    diff[0] += sum(p)
    q = [C*k*t for t in multiply(diff,diff)]
    for i,t in enumerate(diff):
        q[i] -= 2*k*t
    for i,t in enumerate(multiply(g,g)):
        q[i] += t
        q[i+2] -= t
    return certify_positive(controls(q)[0])

def spread(p,C,alpha):
    # K(z) is at least K(u) in the two polar caps, and at most K(u)
    # elsewhere. The caps have total fraction alpha.
    assert 0 < alpha < 1
    u = 1-alpha
    g = p.copy()
    g[0] -= evaluate(p,u)
    certify_positive(controls(transform(g,u,alpha))[0])
    certify_positive(controls(transform([-z for z in g],0,u))[0])
    mean = sum(t*(1-u**(i+1))/(i+1) for i,t in enumerate(p))/alpha
    L = sum(p)-mean
    assert 0 <= C*L <= 1
    return (2-C*L)*L

def tune(T,diff,f,h,price):
    assert diff > 0 and f+(T-1)*h < 0 and price > 0
    lo,hi = 0,3*10**6
    while hi-lo > 1:
        k = (lo+hi)//2
        t = F(k,10**6)
        if diff+2*t*(f+(T-1)*h) >= t*t*price:
            lo = k
        else:
            hi = k
    t = F(lo,10**6)
    assert diff+2*t*(f+(T-1)*h) >= t*t*price
    return 2*t*(f-h)


# Certified lower bounds in millionths, followed by integer lower bounds.
# (T,n): V0, X0, X(high), X(low), P1, islands, sectors, helpers
EXPECTED = {
    (10,29): (295473,23557,24010,23947,810744,40,35,60),
    (10,30): (266375,18811,19853,19026,805822,40,35,60),
    (11,29): (390694,27488,28270,27899,693376,34,29,53),
    (11,30): (361596,23284,24633,23550,689026,34,28,53),
    (12,29): (482514,33994,34788,34541,578697,29,23,44),
    (12,30): (453415,30312,31555,30718,574874,29,23,43),
    (13,29): (570931,42282,42975,43028,465810,23,18,36),
    (13,30): (541833,39035,40065,39642,462477,23,18,36),
}


@lru_cache(None)
def third_upper(k):
    from check import third
    return third(k).hi


def sector_bounds(T,H,single,expected):
    # Local module from note 038, using its own fixed-point scale.
    from check import S as scale
    a = [third_upper(k) for k in range(T)]
    # For each possible number of occupied sectors, how often does
    # each nonempty sign slot occur among those sectors?
    uses = [(), (1,1,1), (2,1,1,1,1), (2,2,2,1,1,1), (2,)*6]
    options = []
    for t,slots in enumerate(uses):
        d = {0:0}
        for r in slots:
            w = {}
            for h,val in d.items():
                for k in range(1,T-h):
                    w[h+k] = max(w.get(h+k,0), val+r*a[k])
            d = w
        options.extend((t,h,v) for h,v in d.items())
    # T bases, each using at most T-1 helpers, at most H in total.
    d = {(0,0):0}
    for _ in range(T):
        w = {}
        for (u,m),val in d.items():
            for t,h,x in options:
                if m+h <= H:
                    key = (t+u,h+m)
                    w[key] = max(w.get(key,0),x+val)
        d = w
    need = single*scale
    fits = [(u,m) for (u,m),x in d.items() if x >= need]
    sectors = min(u for u,m in fits)
    helpers = min(m for u,m in fits)
    assert (sectors,helpers) == expected[-2:]
    N = expected[-3]
    # At the displayed minimum N, at most one repeated sector
    # for twelve bases, none in the other cases.
    rep = 2 if T == 12 else 1
    assert 3*((N-2*rep)*a[1]+rep*a[2]) < need
    if T == 10 and H == 88:
        assert 3*(37*a[1]+2*a[2]) < need
    return sectors,helpers


def check():
    assert min(A) > 0 and len(A)==len(L)
    print('lens intervals',certify_lens(*bernstein(A,False,U,V)))
    qlo = 1-F(RT2+1,2*S)
    qhi = 1-F(RT2,2*S)
    assert qlo > U+V+sum(A) > 0
    island = F(1,4) - F(3*S*acos_bounds(8,9)[0],M*(RT2+1))
    assert 0 < island < F(20529465,10**9)
    for T,(aa,bb,coeffs) in B.items():
        w = [F(v,10**10) for v in coeffs]
        z,den = bernstein(w,True)
        a,b = split(z)
        den <<= len(z)-1
        print('T',T,'failed cells',triangle(a[::-1],a[::-1],a[::-1],den,aa),
              'hit cells',triangle(b,a,a,den,bb))
        f,h = F(aa,10**6),F(bb,10**6)
        assert f > 0 > h
        p = poly([t*t/u for t,u in zip(w,A,strict=True)],False)
        price = sum(p)
        C = {10:243,11:131,12:92,13:64}[T]
        print('reach cells',reach(p,C))
        Wlo = T*(1-3*qhi)-1
        Whi = T*(1-3*qlo)-1
        assert 1 > Whi >= Wlo >= 0
        for n in (29,30):
            expected = EXPECTED[T,n]
            D = 9*T-2*n
            var = (9*T*T-D)*U + (3*T*T-D)*V - D*sum(A) + D*qlo - (3*T*qhi)**2
            diff = var - Whi*(1-Wlo)
            X0 = tune(T,diff,f,h,price)
            high = min((diff+max(F(0),f*m+h*(T-m))**2/price)/(m-1)
                       for m in range(T-2,T+1))
            saving = spread(p,C,X0/(T-5))
            low = tune(T,diff,f,h,price-saving)
            single = 1-Whi+min(high,low)
            estimates = (var,X0,high,low,single)
            assert all(x*10**6 > y for x,y in zip(estimates,expected[:5],strict=True))
            assert (expected[-3]-1)*island < single
            counts = sector_bounds(T,T*(T+2)-D,single,expected)
            print(T,n,D,*(floor_scaled(z) for z in estimates),expected[-3],*counts)
    print('All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
