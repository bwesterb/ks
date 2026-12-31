"""Exact simultaneous equality in the two five-base metric bounds."""
from itertools import combinations
from functools import reduce

# y = 2h, y^4 + 2y^2 - 4 = 0.  This polynomial is irreducible:
# y^2 = sqrt(5)-1 has negative norm, so cannot be a square in Q(sqrt(5)).
class P(tuple):
    def __new__(cls, a):
        if isinstance(a,int):
            a = (a,)
        return tuple.__new__(cls, tuple(a)+(0,)*(4-len(a)))

    def __add__(a,b):
        return P(tuple(x+y for x,y in zip(a,P(b))))

    __radd__=__add__

    def __neg__(a):
        return P(tuple(-x for x in a))

    def __sub__(a,b):
        return a+-P(b)

    def __rsub__(a,b):
        return P(b)+-a

    def __mul__(a,b):
        c=[0]*7
        for i,x in enumerate(a):
            for j,y in enumerate(P(b)):
                c[i+j]+=x*y
        for i in range(6,3,-1):
            c[i-4]+=4*c[i]
            c[i-2]-=2*c[i]
        return P(c[:4])

    __rmul__=__mul__

    def __pow__(a,n):
        return reduce(lambda x,y:x*y,[a]*n,P(1))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),P(0))


def main():
    y=P((0,1))
    a=[(0,2,y),(2,0,y),(1,1,0)]
    b=[cross(a[i-1],a[i]) for i in range(3)]
    mark=[cross(x,z) for x,z in zip(a,b)]
    f=[(1,0,0),(0,1,0),(0,0,1)]
    g=[(4+y*y,-y*y,-y*(2+y*y)),
       (2+y*y,2+y*y,y*(2+y*y)),
       (2-y*y,-2-y*y,2*y)]
    rays=a+b+mark+f+g
    required=set()
    for i in range(3):
        required.update(combinations((i,i+3,i+6),2))
        required.update([(i,3+(i+1)%3),(i,9+i),(3+i,12+i)])
    for base in [(9,10,11),(12,13,14)]:
        required.update(combinations(base,2))
    assert len(required)==24
    for i,j in combinations(range(15),2):
        u,v=rays[i],rays[j]
        assert dot(cross(u,v),cross(u,v))!=P(0)
        assert (dot(u,v)==P(0)) == ((i,j) in required)

    for i,j in combinations(range(3),2):
        u,v=mark[i],mark[j]
        n=4 if (i,j)==(1,2) else 8
        assert (2**n)*dot(u,v)**2 == y**(2*n)*dot(u,u)*dot(v,v)
    volume=dot(cross(mark[0],mark[1]),mark[2])
    lengths=reduce(lambda x,y:x*y,(dot(u,u) for u in mark))
    assert 32**2*volume**2 == (32-y**10)**2*lengths
    print('15 distinct rays, 24 perpendicularities, both bounds attained')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
