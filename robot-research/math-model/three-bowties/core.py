"""One-variable interval bounds and existence for 042b, using integer arithmetic."""
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import S, interval, I, sqrt


def unit(x):
    return I(max(0, x.lo), min(S, x.hi))


def ratio(num, den):
    # The true value is a squared projection or a probability.
    if den.lo <= 0:
        return I(0, S)
    return unit(num/den)


def square(x):
    a, b = x.lo, x.hi
    return I(0 if a <= 0 <= b else min(a*a, b*b)//S,
             -(-max(a*a, b*b)//S))


def torsion(h, case):
    H = h*h
    L = 1-H
    if case == 'BC':
        if h.lo >= L.hi:
            return None
        a = b = ratio(h, L)
        ar = br = 1-a
        hr = L-h
    else:
        r = (sqrt(4-3*H)-h)/2
        if case == 'AG':
            k = r**3-h**3
            if k.hi < (2*h*r).lo:
                return None
            discr = square(k)-4*H*r*r
            if discr.hi < 0:
                return None
            j = k + sqrt(I(max(0, discr.lo), discr.hi))
            a = ratio(2*h, 2*h+j)
            b = ratio(j, j+2*h*r*r)
        else:
            assert case == 'BG'
            a = ratio(r, h+r)
            b = ratio(h, h+r**3)
        ar, br, hr = a*r, b*r, h*r
    return a, b, ar, br, hr


def defect(h, case):
    row = torsion(h, case)
    if row is None:
        return None
    a, b, ar, br, hr = row
    H = h*h
    L = 1-H
    def terms(a, b, ar):
        # Squares for the arrow, cU, dV and the three Y wings at Z.
        x = [a, L*a, ratio(H*a, 1-L*a), H*a, ratio(L*a, 1-H*a)]
        y = [ratio(L*square(h*a+ar)*b, 1-L*a),
             ratio(L*(1-b)*a, 1-H*a),
             ratio(square(1-(H+hr)*a)*b, 1-H*a)]
        return x, y
    x, y = terms(a, b, ar)
    z, w = terms(b, a, br)
    extra = {'A': [y[0], w[0]], 'B': [y[0], w[1]],
             'C': [y[1], w[0]], 'G': [y[2], w[2]]}
    projections = x+z+extra[case[0]]+extra[case[1]]
    return sum(square(1-2*u).lo for u in projections)


def prove(case, goal):
    stack = [(0, S)]
    count, width = 0, S
    while stack:
        l, r = stack.pop()
        count += 1
        width = min(width, r-l)
        z = defect(I(l, r), case)
        if z is None or z*1000 >= S*goal:
            continue
        assert r-l >= S//(2**19), (case, l, r, z)
        mid = (l+r)//2
        stack.extend([(l, mid), (mid, r)])
    print(case, 'defect >=', goal, '/ 1000, boxes', count,
          'minimum width exceeds 2^-', (S//width).bit_length(), sep=' ')


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def existence():
    lo, hi = interval(6823278)/10**7, interval(6823279)/10**7
    assert (lo**3+lo).hi < S < (hi**3+hi).lo
    r = I(lo.lo, hi.hi)
    h, t = r*r, sqrt(r)
    g = sqrt(1-h*h)
    zero, one = interval(0), interval(1)
    x, a, b = (zero,zero,one), (one,zero,zero), (zero,one,zero)
    c, d = (h,g,zero), (-g,h,zero)
    y, z = (zero,one,t), (-g,h,t)
    u, v, p, q = cross(c,y), cross(d,y), cross(a,z), cross(b,z)
    rays = [x,a,b,c,d, y,u,cross(y,u),v,cross(y,v),
            z,p,cross(z,p),q,cross(z,q)]
    bases = [(i,i+j,i+j+1) for i in (0,5,10) for j in (1,3)]
    known = {e for B in bases for e in combinations(B,2)}
    known.update([(1,5),(3,10),(3,6),(4,8),(1,11),(2,13),
                  (7,13),(8,12),(9,14)])
    assert len(known) == 27
    for i, j in combinations(range(15), 2):
        u, v = rays[i], rays[j]
        norms = dot(u,u)*dot(v,v)
        assert norms.lo > 0
        proj = square(dot(u,v))/norms
        assert proj.hi*10 < 9*S
        if (i,j) not in known:
            assert proj.lo*25 > S
        else:
            assert proj.lo == 0
    print('All nonedges separated, all pairs distinct.')


if __name__ == '__main__':
    existence()
    for case in ('BC', 'AG', 'BG'):
        prove(case, 2120)
