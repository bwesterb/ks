"""Integer sign check for the degree-fifteen polynomial in 107zzh."""
from math import comb


def times(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    return p


def check():
    # 2048 R and 2048 H in increasing powers of t.
    h = [1609, 509, -85, 15]
    r = times([4, -9], [4, -9])
    r = times(r, [6, 27, -23])
    assert r[1] == 0
    # 13 * 8 * 2048 U, where U = 11/13 + R - (1-t^4)R'/(8t).
    u = [13*8*q for q in r]+[0]*2
    u[0] += 11*8*2048
    for i in range(2, len(r)):
        u[i-2] -= 13*i*r[i]
        u[i+2] += 13*i*r[i]
    left = times([1,0,3,0,3,0,1], times(h,h))
    right = times([0,1,2,1], times(u,u))
    # Multiply D by 2048^2 * 25600 * 13^2.
    p = [-400*z for z in right]
    for i, x in enumerate(left):
        p[i] += 12663*13**2*x
    assert len(p) == 16
    for a in range(4):
        coeff = [0]*16
        for i, x in enumerate(p):
            for j in range(i+1):
                y = x*4**(15-i)*comb(i,j)*a**(i-j)*(a+1)**j
                for l in range(16-i):
                    coeff[j+l] += y*comb(15-i,l)
        print(a, min(coeff))
        assert min(coeff)>0


if __name__ == "__main__":
    assert __debug__
    check()
