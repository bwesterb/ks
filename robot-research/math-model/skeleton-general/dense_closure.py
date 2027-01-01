"""Arithmetic of the cuts in 034g. Standard library only."""
HAND = [(29,70,7,15), (30,72,8,16), (30,73,7,16), (31,76,8,16)]
DENSE = [(29,69,7,14), (30,72,7,14), (30,75,6,12), (31,75,8,15)]


def bounds(use_dense):
    u = [0,0,1,3,4,6,7,9,11,13]
    for n in range(10, 29):
        b = (11*n*n+469*n-250)//312
        assert u[-1]+2 <= b
        u.append(b)
    if use_dense:
        u[10:19] = [16,18,21,24,26,28,31,33,36]
    return u


def components():
    # c vertices, f internal edges, l neighbours in K, x edges to K.
    for c in range(1, 5):
        for f in range(c-1, min(c, c*(c-1)//2)+1):
            for l in range(1, 13):
                max_x = {(1,0):l, (2,1):l+1, (3,2):min(2*l,l+2),
                         (3,3):l, (4,3):2*l, (4,4):2*l}[c,f]
                for x in range(l, max_x+1):
                    d, rem = divmod(x,c)
                    p = c*d*(d-1)//2 + rem*d
                    assert 4*(f+x) <= 4*c+2*c*l+p
                    if c == 4 and (f != c or x != l):
                        continue
                    q = c-int(f == c)
                    assert 4*(f+x) <= 4*c+2*q*l+p
                    if f+x >= 3*c:
                        assert 4*(f+x) <= 3*c+2*q*l+p


def check(u,n,m,start,h):
    assert max(s for s in range(start,n-2) if u[s]+u[n-s]+n-s >= m) == h
    assert start+(n-h) > h
    excess = []
    for s in range(start, h+1):
        a = n-s
        top = u[s]+u[a]+a-m
        assert top <= 12
        for t in range(5,h-s+1):
            # Lower bound on the number of edges in a block.
            demand = m-u[s]-u[a-t]-a+1
            if t == 5 and s == start:
                assert demand >= 5
            else:
                assert demand > u[t]
        for k in range(1,top+1):
            r = a-k
            # The first charge, with at most four units per deep ray.
            base = 8*(u[s]+2*a-m)
            if s == start and k <= 9:
                assert base+k*(k+5) < 0
                continue
            if s == start:
                for c in (2,3,4):
                    assert m-u[s]-r-u[a-c] > [0,0,3,4,6][c]
            # Three units per deep ray, after discounting cyclic components.
            margin = base+k*(k+1)
            if margin >= 0:
                excess.append((s,k,margin))
                for c in range(1,5):
                    assert m-u[s]-r-u[a-c] >= 3*c
                assert margin < 2*r
    print(n,m,start,h,excess)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    components()
    for dense, rows in [(False,HAND), (True,DENSE)]:
        u = bounds(dense)
        print(u)
        for args in rows:
            check(u,*args)
