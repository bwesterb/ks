"""077e. Exact tables and checks for ten independent rays on thirty."""
from array import array
from fractions import Fraction
from itertools import product
from math import ceil
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from enclosures import S, interval, sin, cos, c, f, fp, pi

# 200 ticks per degree. Local costs are in billionths of probability.
k = 200
K = 90*k
L = 100000
Q = 10**8
G = 15732
LEG = {4:54904, 6:86678, 8:9802, 22:2418, 30:10661}
CAP = {3:145792, 4:242656, 5:16888}

# Upper triangles of two skew-symmetric matrices. Unpaired, then paired.
E = (
    (
        (-1000000, -1000000, -1000000, -1000000, -1000000, -1000000, -1000000, -1000000),
        (12656, -611295, -402192, -193090, -729355, -520252, -311150),
        (-710001, -511344, -309602, -828061, -613038, -427662),
        (64416, 298509, -236120, -171704, 62390),
        (166726, -236120, -119188, 50314),
        (-452417, -284414, -116412),
        (1648, 180450),
        (168002,),
    ),
    (
        (-92433, 167522, -763880, -503925, -243970, -1000000, -740045, -480090),
        (171860, -704441, -529453, -176811, -878805, -605162, -281370),
        (-809552, -625795, -305665, -978222, -655051, -300530),
        (73372, 312993, -250528, -131585, 76873),
        (274924, -238693, -54599, 199215),
        (-611761, -350633, 42351),
        (52917, 270329),
        (176474,),
    ),
)
POINTS = (
    (
        -131019, -130087, -127654, -123057, -115647, -104783, -89821, -70111,
        -44993, -13798, 0, 0, 0, 0, 0, 0,
        0, -1631, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, -7588,
        -15278, -19906, -26834, -35264, -49575, -64416, -77944,
    ),
    (
        -222525, -221592, -219160, -214562, -207152, -196288, -181326, -161616,
        -136499, -105303, -67744, -35027, -9515, 11035, 27612, 36597,
        36597, 36597, 36597, 36597, 36597, 36597, 36597, 36597,
        36597, 34380, 27813, 19811, 10339, 0, -11844, -25934,
        -40982, -56013, -70893, -85956, -100739, -115580, -129978,
    ),
)
ARC = {15: 43401, 20: 42073, 23: 41079, 25: 40329, 26: 39928, 27: 39508, 28: 39070, 29: 38613}
B = (
    (0, 4, 40, 1079),
    (1, 4, 34, 1079),
    (0, 5, -20, 22334),
    (0, 5, -23, 6380),
    (1, 5, -20, 12056),
    (1, 5, -23, 17231),
    (1, 5, -25, 19181),
    (1, 5, -26, 9345),
    (1, 5, -27, 8770),
    (1, 5, -28, 7914),
    (1, 5, -29, 5134),
    (1, 5, 15, 1505),
    (1, 5, 20, 3843),
    (1, 5, 23, 4167),
    (0, 6, 15, 5542),
    (0, 6, -20, 25654),
    (0, 6, -23, 3604),
    (0, 6, -26, 1128),
    (1, 6, -15, 48050),
    (1, 6, -20, 26649),
    (1, 6, -23, 25224),
)

def angle(a):
    return pi*a/180


def lo(x,m=Q):
    return (x.lo*m)//S


def hi(x,m=Q):
    return -((-x.hi*m)//S)


def grid():
    # Compute both the half-angle and whole-angle tables by
    # a single recurrence. The angles over a semicircle
    # needed for the inverse cosines are obtained by reflection.
    a = pi/(4*K)
    s,c0 = sin(a),cos(a)
    x,y = interval(1),interval(0)
    C,D = [],[]
    for _ in range(2*K+1):
        C.append(x)
        D.append(y)
        x,y = x*c0-y*s,x*s+y*c0
    return C,D


def generator():
    C,D = grid()
    cs,sn = C[::2],D[::2]

    # The arm corrections. ARC[h] is a fraction of a turn in
    # units of 1/L. Check all pairs, including equal cutoffs.
    for i,j in product(ARC,repeat=2):
        a,b = ARC[i],ARC[j]
        assert 0<2*a<L and 0<2*b<L
        assert cos(pi*(L-a-b)/L).hi <= (cs[i*k]*cs[j*k]).lo

    def charge(p,j,positive):
        return sum(Fraction(w*L,L if h>0 else ARC[-h])
                   for q,d,h,w in B if p==q and d==j and (h>0)==positive)

    gamma = [ceil(sum(max(charge(p,j,b) for p in (0,1))
                      for b in (True,False))) for j in (4,5,6)]
    gamma[2] = max(gamma[2],324885)
    print('Arm coefficients',gamma,flush=True)
    for j in (4,5,6):
        for p in (0,1):
            assert sum(w for q,d,h,w in B if q==p and d==j)<=gamma[j-4]

    # Pair kernel, multiplied by L. The second derivative of
    # P_m(cos t) in radians is bounded by m^2, see 077e.
    def polynomial(u):
        a,b = interval(1),u
        val = interval(G)
        for t in range(2,max(LEG)+1):
            a,b = b,((2*t-1)*u*b-(t-1)*a)/t
            if t in LEG:
                val -= LEG[t]*b
        return val
    error = (pi/(2*K))**2*sum(w*t*t for t,w in LEG.items())/8
    val = [polynomial(v) for v in cs]
    half = cs+[-v for v in reversed(cs[:-1])]

    def count(t,h):
        # Lower bound in units of 1/(2K) for a moving cap.
        if t <= 45*k-h*k:
            return 2*K
        if t >= 45*k+h*k:
            return 0
        z = (c-cs[t]*cs[h*k])/(sn[t]*sn[h*k])
        i,j = 0,2*K
        while j-i>1:
            m = (i+j)//2
            if half[m].lo>=z.hi:
                i = m
            else:
                j = m
        return i

    # Entry i covers the closed interval [i,i+1] in ticks.
    kernel = []
    for i in range(K):
        poly = min(lo(val[j]-error,1) for j in (i,i+1))
        cap = sum(count(i+1,h)*w for h,w in CAP.items())//(2*K)
        kernel.append(poly+cap)
    kernel.append(lo(val[K],1))
    print('Minimum pair kernel',min(kernel),flush=True)
    assert min(kernel)>=0

    yield 7000*L - 29*G - sum(LEG.values()) - 8*sum(CAP.values())
    yield kernel[-1]
    yield from gamma
    for A in E:
        assert len(A)==8 and all(len(row)==8-i for i,row in enumerate(A))
        for i,j in product(range(9),repeat=2):
            yield A[i][j-i-1] if i<j else -A[j][i-j-1] if j<i else 0

    def cutoff(h):
        target = cs[abs(h)*k]
        # cos(a)^2 > sin(a)^2 cos(h) or sin(a)^2 cos(h)^2.
        if h<0:
            target = target**2
        a,b = K//2,K
        while b-a>1:
            j = (a+b)//2
            if (cs[j]**2).lo > (sn[j]**2*target).hi:
                a = j
            else:
                b = j
        return a

    assert len({(p,j,h) for p,j,h,w in B})==len(B)
    for penalty in (False,True):
        for p,j in product((0,1),(4,5,6)):
            rows = [(abs(h)*k if penalty else cutoff(h),w)
                    for q,d,h,w in B if p==q and d==j]
            for i in range(K+1):
                yield sum(w for t,w in rows if (i<t if penalty else i<=t))

    # Integer input for the comparison of gaps.
    yield hi(4*pi)
    yield lo(D[15*k]/C[15*k])
    yield hi(D[15*k]/C[15*k])
    yield lo(1/cs[5*k]-1)
    yield lo(sn[5*k]/cs[5*k])
    for i in range(39*k,55*k+1):
        yield lo(D[i]/C[i])
    for i in range(39*k):
        yield max(0,lo(sn[i]))
        yield hi(cs[i])
        yield hi(D[i+1]/C[i+1])
    for a in POINTS:
        assert len(a)==39
        yield from a

    yield from (2*v for v in kernel)

    # Concavity slack from the tangent at the equal-gap division.
    # An upper bound for f(t) with sin(t/2)/sqrt(2) <= 1/2.
    def upper(t):
        u = c*D[t]
        term = u
        total = interval(0)
        for i in range(20):
            total += term
            term = term*u**2*(2*i+1)**2/((2*i+2)*(2*i+3))
        return 2*(total+interval(1)/(2**39))/pi

    angles = [pi*t/(2*K) for t in range(K+1)]
    values = [upper(t) for t in range(K+1)]
    for j in range(0,10):
        a = pi/(2*j) if j else interval(0)
        start,slope = f(a),fp(a)
        yield hi(start,j*10000*L)
        slack = [max(0,lo(start+(t-a)*slope-y,10000*L))
                 for t,y in zip(angles,values)]
        for t in range(K+1):
            # The slack decreases up to a, then increases.
            if j and t*j<=K<=(t+1)*j:
                s = 0
            else:
                s = min(slack[t],slack[min(t+1,K)])
            if not j:
                yield s//2 + (kernel[t] if t<K else 0)
            else:
                yield s + (2*kernel[t] if j>1 else 0)


EXPECTED = """High degrees 445 boxes, excess 195759
Degree 2 words 1 boxes 1
Degree 3 words 1 boxes 1
Degree 4 words 4 boxes 3242
Degree 5 words 6 boxes 1892110
Degree 6 words 21 boxes 686705
Degree 7 words 35 boxes 22435
Degree 8 words 116 boxes 46246
"""


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',
                        HERE/'all_thirty.cpp','-o',exe],check=True)
        a = array('i',generator())
        assert a.itemsize==4
        result = subprocess.run([exe],input=a.tobytes(),stdout=subprocess.PIPE,check=True)
        out = result.stdout.decode('ascii')
        print(out,end='')
        assert out==EXPECTED


if __name__=='__main__':
    main()
