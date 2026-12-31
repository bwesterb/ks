"""Integer polynomial and number field calculations for 057t."""
from fractions import Fraction
from math import lcm
from itertools import product


class Poly(dict):
    """Sparse integer polynomials in x,y. The keys are exponent pairs."""
    def __init__(self,x):
        if isinstance(x,int):
            x = {(0,0):x}
        super().__init__((k,v) for k,v in x.items() if v)

    def __add__(a,b):
        x = dict(a)
        for i,z in Poly(b).items():
            x[i] = x.get(i,0)+z
        return Poly(x)

    __radd__ = __add__

    def __neg__(a):
        return Poly({i:-x for i,x in a.items()})

    def __sub__(a,b):
        return a+-b

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        x = {}
        for (u,v),z in a.items():
            for (p,q),h in Poly(b).items():
                i = u+p,v+q
                x[i] = x.get(i,0)+z*h
        return Poly(x)

    __rmul__ = __mul__

    def __pow__(a,n):
        return Poly(1) if n==0 else a*a**(n-1)

    def divide(a,b):
        old = a
        q = Poly(0)
        i,j = max(b)
        assert abs(b[i,j])==1
        while a:
            u,v = max(a)
            if u<i or v<j:
                return None
            term = Poly({(u-i,v-j):a[u,v]//b[i,j]})
            a = a-term*b
            q += term
        assert old==q*b
        return q


def strip(v,divisors):
    v = tuple(map(Poly,v))
    assert any(v)
    for p in divisors:
        while True:
            w = tuple(x.divide(p) for x in v)
            if None in w:
                break
            v = w
    return v


class K(tuple):
    """Coefficients in ascending order modulo the current monic polynomial."""
    @staticmethod
    def select(f,p):
        assert f[-1]==1 and p in (2,3)
        n = len(f)-1
        # Check irreducibility by trying all possible short monic factors.
        for d in range(1,n//2+1):
            for w in product(range(p),repeat=d):
                y = list(f)
                for k in reversed(range(d,n+1)):
                    for j,u in enumerate(w):
                        y[k-d+j] -= y[k]*u
                assert any(v%p for v in y[:d]),(f,p,w)
        K.n,K.f = n,f[:-1]

    def __new__(cls,x):
        if isinstance(x,int):
            x = [x]
        x = list(x)
        n = cls.n
        while len(x)>n:
            t = x.pop()
            for j,u in enumerate(cls.f):
                x[j-n] -= t*u
        return tuple.__new__(cls,x+[0]*(n-len(x)))

    def __add__(a,b):
        return K(x+y for x,y in zip(a,K(b)))

    __radd__ = __add__

    def __neg__(a):
        return K(-x for x in a)

    def __sub__(a,b):
        return a+-b

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        b = K(b)
        x = [0]*(2*K.n-1)
        for i,t in enumerate(a):
            if t:
                for j,u in enumerate(b):
                    x[i+j] += t*u
        return K(x)

    __rmul__ = __mul__

    def __pow__(a,n):
        return K(1) if n==0 else a*a**(n-1)

    def __bool__(a):
        return any(a)

    def inverse(a):
        n = K.n
        cols = [a*K([0]*i+[1]) for i in range(n)]
        M = [[Fraction(col[j]) for col in cols]+[Fraction(j==0)] for j in range(n)]
        for i in range(n):
            k = next(k for k in range(i,n) if M[k][i])
            M[i],M[k] = M[k],M[i]
            M[i] = [x/M[i][i] for x in M[i]]
            for j in range(n):
                if j!=i:
                    M[j] = [x-y*M[j][i] for x,y in zip(M[j],M[i])]
        out = K(row[-1] for row in M)
        assert a*out==K(1)
        return out


def reduce_ray(v):
    assert any(v)
    k = next(x for x in v if x).inverse()
    w = tuple(x*k for x in v)
    d = lcm(*(c.denominator for x in w for c in x))
    out = tuple(K(int(c*d) for c in x) for x in w)
    assert out==tuple(d*x for x in w)
    return out
