"""Directed local savings and graph-independent price functions for 046f."""
from functools import lru_cache
from itertools import product
import backup as bk
import mixture as mx

A, UNIT, S, Q = bk.A, bk.UNIT, bk.S, bk.Q
K = 145450
# Codes 0,10,11,20,21,22 give the unordered types from 046.
# Code 99 means multiplicity >= 3.
D = {
    (): ((187901,120221), (215703,218050), (233285,234809)),
    (0,): ((114641,103767), (162482,196246)),
    (10,): ((145865,133206), (178553,239143)),
    (20,): ((187901,155626), (215703,279084)),
    (99,): ((114641,80389), (142382,156539)),
    (10,10): ((71451,71959),),
    (10,11): ((89991,113995),),
    (10,21): ((114641,155626),),
    (10,99): ((35725,36233),),
    (11,11): ((132027,156031),),
    (11,21): ((144353,185339),),
    (11,99): ((77761,78269),),
    (21,21): ((187901,228887),),
    (21,99): ((114641,155626),),
    (99,99): ((0,508),),
}


def far_bad(i):
    # cos t <= sin t (cos theta - sin theta), t folded to [0,pi/2].
    theta = bk.pi*i/bk.ANGLE
    c = (bk.cos(theta)-bk.sin(theta)).hi
    first = next((k for k in bk.us if bk.C[k].lo*S <= bk.C[Q//2-k].hi*c), Q//2)
    w = [max(0, bk.W[0].hi-v) for v in bk.L[max(0,first-1):]]
    return bk.ceil(UNIT*sum(a+b for a,b in zip(w,w[1:])), Q*S)


def cells():
    h = mx.cand['make_h']()
    h0, n = mx.cand['h0'], mx.cand['N']
    step = bk.ANGLE//(4*128)
    for a in range(0,bk.ANGLE//4,step):
        b = a+step
        i = 4*n*b//bk.ANGLE
        assert i*bk.ANGLE == 4*n*b
        co = bk.ceil(UNIT*(h0-h[i]-h[2*n-i]).hi, 2*S)
        L = min(A,bk.single(b))
        cost = 68*(A-L)
        mixed = cost + 4*max(0,25*K-17*A-8*co)
        assert 25*K >= 17*A+8*122963
        both = 2*bk.bad(a)[0]
        J = (mx.bad(a), far_bad(a))
        j = tuple(min(both,v) for v in J)
        yield ((cost,mixed),L,J,j)  # j holds TWICE the single-blocker bound


def price(kind, leaf, mode, cell, side):
    # Savings multiplied by 68. Leaf distinguishes the two incidences of type 10.
    _,_,J,j = cell
    s,t = j[side],2*J[side]
    if kind == 99:
        return 0
    if kind == 'private':
        v = (2*A,159764)[mode]*2-t
    elif kind in (20,21):
        v = 4*A-t
    elif kind == 0:
        v = min(2*79414-s,2*158827-t)
    elif kind == 10 and leaf:
        v = 2*226976-t
    elif kind == 10:
        v = min(2*71452-s,2*208697-t)
    else:
        assert kind==11
        v = min(2*A-s,2*223952-t)
    return 17*max(0,v)


def local(key, mode, angles):
    leaf = len(key)<2
    x,y = key+('private',)*(2-len(key))
    one = min(cell[0][mode] + price(x,leaf,mode,cell,f) + price(y,leaf,mode,cell,1-f)
              for cell,f in product(angles,(0,1)))//68
    if not leaf:
        return (one,)

    offers = [(cell[0][mode],2*cell[1],cell[3][f],price(x,leaf,mode,cell,1-f))
              for cell,f in product(angles,(0,1))]
    two = min(c+d+17*(max(0,L-b)+max(0,M-a))+max(v,w)
              for c,L,a,v in offers for d,M,b,w in offers)//68
    if key:
        return (one,two)
    three = 3*min(2*c[mode] + 68*L - 17*sum(j) for c,L,_,j in angles)//136
    return (one,two,three)


@lru_cache(None)
def circle(r,k):
    if not k:
        return 0
    # Circle estimate C(r,k) in units of 1e-7.
    value = (2*r+k)*bk.f(bk.pi*r/(2*r+k))
    return bk.ceil(UNIT*(3*value.hi-2*r*S), 3*S)


def V(m):
    return min(404402,min(m,2)*A+max(0,m-2)*26240)


low = {
    0: (0,234938,469875,562925),
    10: (A,382500,545985),
    11: (2*A,535000),
}


@lru_cache(None)
def U(r,z,j,m):
    """Upper cost at a shared ray. j is the largest shared mate count."""
    k = z+m
    if r==2:
        code = 10*j+(z-j)
        table = low.get(code,())
        if m < len(table):
            return table[m]
        if j==2:
            return 2*A+V(k-2)
        return min(k*A,circle(2,k))
    out = min(circle(r,k), (m*circle(r,2)+z*circle(r-1,2)+1)//2)
    if j==2:
        out = min(out,circle(r-1,2)+V(k-2))
    return out


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert 25*2*K - 8*(2*446582-323600) == 17*159764
    assert 25*(K-2540) >= 8*446582
    angles = list(cells())
    for key,prices in D.items():
        check = tuple(zip(local(key,0,angles),local(key,1,angles)))
        print(key,check)
        assert prices == check
