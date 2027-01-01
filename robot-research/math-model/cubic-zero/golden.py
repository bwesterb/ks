"""Exact coefficient checks for the seven golden-ratio candidates of 091u."""
from math import comb


class P(tuple):
    """Polynomial in t, low coefficients first. Each pair is a+bY, Y²=1-Y."""
    def __new__(cls, a):
        if isinstance(a, int):
            a = [(a, 0)]
        p = list(a)
        while p and p[-1] == (0, 0):
            p.pop()
        return tuple.__new__(cls, p)

    def __neg__(self):
        return P((-a, -b) for a,b in self)

    def __add__(self, other):
        q = P(other)
        r = list(self) + [(0,0)]*max(0,len(q)-len(self))
        for i,(c,d) in enumerate(q):
            a,b = r[i]
            r[i] = a+c, b+d
        return P(r)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) + (-self)

    def __mul__(self, other):
        q = P(other)
        r = [(0,0)]*(len(self)+len(q)-1)
        for i,(a,b) in enumerate(self):
            if a or b:
                for j,(c,d) in enumerate(q):
                    if c or d:
                        u,v = r[i+j]
                        r[i+j] = u+a*c+b*d, v+a*d+b*c-b*d
        return P(r)

    __rmul__ = __mul__


def sign(a,b):
    # 2(a+bY) = (2a-b) + b sqrt(5).
    x = 2*a-b
    w = x if x*x > 5*b*b else b
    return (w > 0) - (w < 0)


def positive(p, cut=1, low=True, high=True):
    """Require p(cut)>0 and nonnegative coefficients after substitution."""
    n = len(p)-1
    assert n >= 0
    assert sign(sum(a*cut**i for i,(a,b) in enumerate(p)),
                sum(b*cut**i for i,(a,b) in enumerate(p))) == 1
    for below in (True,False):
        if not (low if below else high):
            continue
        r = [(0,0)]*(n+1)
        for i,(a,b) in enumerate(p):
            if not (a or b):
                continue
            # (1+t)^n p(cut*t/(1+t)) or p(cut+t)
            for j in (range(i,n+1) if below else range(i+1)):
                w = (cut**i * comb(n-i,j-i) if below else
                     cut**(i-j) * comb(i,j))
                u,v = r[j]
                r[j] = u+w*a, v+w*b
        assert all(sign(a,b) >= 0 for a,b in r)
    return n


Y = P([(0,1)])
t = P([ (0,0), (1,0) ])
metric = (Y*t, Y*t*t, 1+t)


def dot(a,b):
    return sum(m*x*y for m,x,y in zip(metric,a,b))


def cross(a,b):
    v = [m*x for m,x in zip(metric,a)]
    w = [m*x for m,x in zip(metric,b)]
    return tuple(v[i-2]*w[i-1]-v[i-1]*w[i-2] for i in range(3))


def block(a,b,c):
    x,y,z = dot(a,a),dot(b,b),dot(c,c)
    p,q,r = dot(a,b),dot(a,c),dot(b,c)
    return x*y*z - p*p*z - q*q*y - r*r*x - 2*p*q*r


X = (1+t,Y*(1+t),Y*t)
A,C,D = (1,0,0),(0,1,0),(1+t,0,Y*t)
E,F,K = (1+Y*(1+t),1,-Y*t),(1,1,1+Y),(1,1,0)
CE,DF = cross(C,E),cross(D,F)


def direct(i):
    if i in (0,1,2,3):
        G = (cross(A,F),DF,CE,CE)[i]
        Q = CE if i == 1 else DF
        H = cross(cross(X,G),G)
        R = cross(H if i in (1,2) else K,Q)
        S = cross(R,Q)
        if i == 0:
            N = CE
            P0 = cross(N,S)
            O = cross(N,P0)
            return dot(H,O)
        return block(H,K,S)
    N,Q = DF,CE
    if i == 5:
        O = cross(N,cross(N,K))
        R = cross(Q,cross(O,Q))
    else:
        assert i == 6
        R = cross(Q,cross(K,Q))
        O = cross(N,cross(N,R))
    return block(O,R,X)


def quadratic():
    Q = DF
    R = cross(Q,cross(K,Q))

    def at(v):
        G = (1+t-t*v, v*(1+Y*(1+t)), 1+Y*(1+t))
        assert not dot(E,G)
        return (dot(X,R)*dot(G,G)-dot(X,G)*dot(R,G),block(C,K,G))

    # Twice the coefficients of the two quadratics in v.
    (a,b,c),(d,e,h) = [(u+w-2*z,u-w,2*z)
                       for u,w,z in zip(at(1),at(-1),at(0))]
    p,q = a*e-d*b,a*h-d*c
    return [positive(a,2),positive(4*a*c-b*b,2,high=False),
            positive(p*b-2*q*a,2,low=False),
            positive(p*p*c-p*q*b+q*q*a,2,low=False)]


def check():
    assert not dot(E,F)
    print('degrees in rows 0,1,2,3,5,6',
          [positive(-direct(i)) for i in (0,1,2,3,5,6)])
    print('degrees in row 4',quadratic())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    check()
