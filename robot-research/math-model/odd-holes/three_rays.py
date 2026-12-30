"""Directed evaluation of the three-ray spherical minimum in 052b."""
from math import isqrt

S = 1 << 27
M = isqrt(S*S//2)+1
U = 10**11
ZERO = (0,0)


def high(sign,interval):
    return interval[1] if sign>0 else -interval[0]


def contribution(r,a,b,l,h):
    # r,a,b are intervals for the three inner products times S.
    # l,h bound S^2 times the determinant of their Gram matrix.
    # Round the positive prefactor down in units of 1/S.
    w = isqrt(S*S-r[1]*r[1])
    score = 0
    for eps in (1,-1):
        for eta in (1,-1):
            d = S+high(eps,r)+high(eta,a)+high(eps*eta,b)
            # Round the signed ratio up in units of 1/U.
            if d==0:
                bound = U if l==0 else 0
            else:
                num = d*d*(S+high(-eps,r) if d>0 else S-high(eps,r))
                den = num+2*(l if d>0 else h)*S
                t = isqrt((U*U*num)//den)
                bound = min(t+1,U) if d>0 else -t
            score += U-bound
    return w*score


def verify():
    stack = [(0,S,0,S)]
    boxes,least = 0,S
    while stack:
        a,A,b,B = stack.pop()
        if b>A or b>M or a>M:
            continue
        x,y = (a,min(M,A)),(b,min(M,B))
        l = max(0,S*S-x[1]**2-y[1]**2)
        h = S*S-a*a-b*b
        if h<0:
            continue
        total = (contribution(ZERO,x,y,l,h)+contribution(x,ZERO,y,l,h)
                 +contribution(y,ZERO,x,l,h))
        # Need total / (2US) >= (1 - 3*0.080) pi.
        if total*113*25>=355*19*2*U*S:
            boxes += 1
            least = min(least,A-a)
            continue
        assert A-a>1,(a,A,b,B)
        i,j = (a+A)//2,(b+B)//2
        stack.extend([(a,i,b,j),(i,A,b,j),(a,i,j,B),(i,A,j,B)])
    print('boxes',boxes,'minimum dyadic side',least,'/',S)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
