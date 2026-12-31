"""Funk averages for one-failure regions. Exact checks for 039g."""
from fractions import Fraction as Q
from math import ceil

from caps import RHO_HI, RHO_LO
import higher

COSINES = tuple(Q(t,10**6) for t in (998542,993956,988771,978031))
WEIGHTS = tuple(Q(t,10**5) for t in (4515,4577,2015,3653))
COST = Q(154,1000)
GAMMA = Q(2825,10000)
BETA = Q(4941,10000)
F = Q(20529465,10**9)


def legendre(x, n):
    p = [Q(1), x]
    for j in range(1,n):
        p.append(((2*j+1)*x*p[j]-j*p[j-1])/(j+1))
    return p


def check_spectrum():
    n = 200
    sites = {Q(0), *COSINES, *(2*x*x-1 for x in COSINES)}
    p = {x: legendre(x, n+1) for x in sites}
    def modified(l):
        return p[0][l] + sum(w*(2*p[x][l]-p[2*x*x-1][l]-1)
                             for w,x in zip(WEIGHTS,COSINES))
    assert modified(0) == 1
    assert modified(2) >= -BETA
    assert min(modified(l) for l in range(4,n,2)) >= -GAMMA
    # Uniform tail bound for every degree at least n.
    borders = {}
    for x in sites:
        value = p[x][n]**2 + (p[x][n+1]-x*p[x][n])**2/(1-x*x)
        borders[x] = next(Q(j,1000) for j in range(1001)
                          if j*j >= 10**6*value)
    assert borders[0]+sum(w*(1+2*borders[x]+borders[2*x*x-1])
                          for w,x in zip(WEIGHTS,COSINES)) < GAMMA


def check(t, b, area):
    a = Q(area, 10**6)
    assert higher.lower(t, 9*t-2*b) > a
    lo = 2-t*(1-3*RHO_LO)
    hi = 2-t*(1-3*RHO_HI)
    assert a > hi > lo
    c = 5*(BETA-GAMMA)
    prob = a*a-GAMMA*a*(1-a)-c*(a-lo)**2
    assert 1+GAMMA > c
    assert 2*(1+GAMMA)*a - GAMMA - 2*c*(a-lo) > COST
    dist = prob-COST*a
    print(t, b, area, int(prob*10**6), max(0,int(dist*10**6)),
          ceil(2*prob/F), max(0,ceil(2*dist/F)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_spectrum()
    for t, area in enumerate((574874,462477,351253,240898), 12):
        check(t,30,area)
    for t, area in enumerate((578697,465810,354265,243619), 12):
        check(t,29,area)
    check(14,32,345097)
    check(15,34,229705)
