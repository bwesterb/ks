"""Integer angular certificates for joint winners in 055c."""
from math import isqrt

N = 192
M = 96
S = 960000000
assert S%M==0


def ceil(a,b):
    return -(-a//b)


def height(u,lo,hi):
    """Upper bound on S*u/sqrt(1+t^2+u^2) at scaled arguments."""
    t = lo if u>=0 else hi
    root = isqrt(S*S+t*t+u*u)
    return ceil(u*S,root+(u<0))


def slice_bound(lo,hi):
    disk = isqrt(max(0,2*S*S-lo*lo))+1
    out = []
    for i in range(M):
        a,b = S*i//M,S*(i+1)//M
        u,v = isqrt(S*S+a*a)+1,isqrt(S*S+b*b)+1
        L = max(-disk,min(a*lo//S-u,b*lo//S-v))
        g = ceil((v-lo)*S,b)
        if a:
            g = max(g,ceil((u-lo)*S,a))
        elif lo<=S:
            g = disk
        H = min(disk,v+ceil(b*hi,S),g)
        if H<L:
            out.append((0,0))
        else:
            out.append((-height(-L,lo,hi),height(H,lo,hi)))
    return 2*height(disk,lo,hi),out


def verify():
    area,disks,rows = [],[],[]
    a = isqrt(S*S//2)
    for j in range(N):
        lo = (N+j)*a//N
        hi = ceil((N+j+1)*(a+1),N)
        area.append(ceil((hi-lo)*S*S,S*S+lo*lo))
        disk,row = slice_bound(lo,hi)
        disks.append(disk)
        rows.append(row)

    def integral(widths):
        v = total = 0
        for w,z in zip(reversed(widths),reversed(area)):
            v = max(w,v)
            total += v*z
        return ceil(total*10**7*100000,S*S*314159)

    parts = list(zip(*rows))
    neg = [tuple((-b,-a) for a,b in p) for p in parts]
    one = max(integral([b-a for a,b in p]) for p in parts)
    two = 0
    for i,p in enumerate(parts):
        for q in parts[:i+1]+neg[:i+1]:
            val = integral([b-a+d-c-max(0,min(b,d)-max(a,c))
                            for (a,b),(c,d) in zip(p,q)])
            two = max(two,val)
    three = integral([min(disk,3*max(b-a for a,b in row))
                      for disk,row in zip(disks,rows)])
    many = integral(disks)
    print('one',one,'two',two,'three',three,'many',many)
    assert one<=670000 and two<=840000 and three<=1120000 and many<=1160000


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
