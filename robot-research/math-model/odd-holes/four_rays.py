"""A same-side pair of perpendicular rays bounds the odd-cycle projection minimum."""
from math import isqrt

# Fixed denominator for outward rounding of transformed slopes and weights.
U = 1 << 29


def turn(i, n):
    # cos, sin, denominator for twice atan(i/n)
    return n*n-i*i, 2*n*i, n*n+i*i


def frame(u,v,t,n):
    x,y,a = turn(u,n)
    c,s,b = turn(v,n)
    w,r,d = turn(t,n)
    # X=e1, Y=e2. V1=Z, V2=W, V3=Z cross W.
    return (a*b*d,
            (y*c*d, y*s*d, x*b*d),
            (x*c*w + a*s*r, x*s*w - a*c*r, -y*b*w),
            (x*c*r - a*s*w, x*s*r + a*c*w, -y*b*r))


def endpoint(d,k,L):
    # Lower bound in units 1/U, plus one gives an upper bound.
    f = d*d*k
    if not f:
        assert L
        return 0
    q = isqrt(U*U*f//(f+L))
    return q if d>=0 else -q-1


def interval(V,r,p,q,g,eps):
    # Outward rounding in units of 1/U for the forbidden interval.
    x = V+eps*r
    k = V-eps*r
    y = (p+eps*q)*(1 if g>=0 else -1)
    L = 2*g*g*V
    return (max(-U,endpoint(-x-y,k,L)), min(U,endpoint(x-y,k,L)+1))


def wall(V,r,a,b,h,c,d,g):
    weight = isqrt(U*U*(V*V-r*r)//(V*V))
    ans = 0
    for eps in (1,-1):
        l,m = interval(V,r,a,b,h,eps)
        i,j = interval(V,r,c,d,g,eps)
        ans += 2*U-(m-l)-(j-i)+max(0,min(m,j)-max(l,i))
    return weight*ans


def total(V,Z,W,N):
    a,b,e = Z
    c,d,f = W
    g,h,k = N
    # det(X,Y,Z), det(X,Y,W), det(X,Z,W), det(Y,Z,W) = e,f,g,h.
    return (wall(V,0, a,b,e, c,d,f)
            + wall(V,0, a,c,g, b,d,h)
            + wall(V,a, 0,b,-e, c,0,g)
            + wall(V,b, 0,a,e, d,0,h)
            + wall(V,c, 0,d,-f, a,0,-g)
            + wall(V,d, 0,c,f, b,0,-h))


def verify():
    N = 8
    stack = [(u,v,t,N) for u in range(N) for v in range(N//2)
             for t in range(-N,N)]
    result = {}
    while stack:
        u,v,t,n = stack.pop()
        if 32*(u+1)<=n or 1000*v>=415*n:
            continue
        V,Z,W,K = frame(2*u+1,2*v+1,2*t+1,2*n)
        if ((Z[0]-abs(W[0]))*n>4*V or
                (abs(W[1])-abs(W[0]))*n>4*V):
            continue
        # Need total/(2 U^2) >= pi*(.80725 + 2.154 h - 6 h^2), h=1/n.
        if (total(V,Z,W,K)*11300000*n*n >=
                355*(80725*n*n+215400*n-600000)*2*U*U):
            result[n] = result.get(n,0)+1
            continue
        assert n<2048,(u,v,t,n)
        stack.extend((i,j,k,n*2)
                     for i in [2*u,2*u+1]
                     for j in [2*v,2*v+1]
                     for k in [2*t,2*t+1])
    print(sorted(result.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
