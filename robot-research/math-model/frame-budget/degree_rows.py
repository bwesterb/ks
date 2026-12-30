"""Integer arithmetic for 048b. No graphs are generated."""

from math import isqrt


def edges(v):
    if v == 0:
        return 0
    return min(3*v//2, isqrt(v*v*(v-1))//2,
               {8: 9, 9: 11, 10: 13}.get(v, 3*v))


def rows():
    for n in range(25, 31):
        p, w = 2*n-42, 42-n
        for a in range(8):
            for b in range(8-a):
                if (p-2*a-b) % 3:
                    continue
                loose = (p-2*a-b)//3
                c = 14-loose-a-b
                if min(loose, c) < 0:
                    continue
                k = w-3*c+edges(c)
                u = min(a//2, edges(b+c)+a-w)
                if min(k, u) < 0 or k+min(k, u) < 3:
                    continue
                if a+b == 7 and u < 2:
                    continue
                yield n, loose, a, b, c, k, u


A = 155524
for M in range(3, 7):
    slack = A*70 - 10**7 - 218110*M - 226524*(M%2)
    print('M =', M, 'slack =', slack)
print('n loose a b c K U')
for row in rows():
    print(*row)
