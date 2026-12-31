"""Weighted maximum cap selections. Checks for 039f."""
from fractions import Fraction as Q
from math import ceil

from caps import H, MIDDLE, RHO_LO, RHO_HI, check_lens, variance
from expansion import F, S, interval, pi, asin, stats

# Cost for the linear combination of the degree-two and degree-four
# features that is at least 1/30 off the cap.
R = Q(5,21)**2/MIDDLE[1] + Q(8,35)**2/MIDDLE[2]


def bound(w, m, d2):
    # Positive integral weights of sum w, sum of squares at least d2.
    # No cap has weight above m.
    d = m-w*RHO_LO
    assert 0 < d < 1 and d2 >= w
    v = variance(w,d2,MIDDLE)
    def extra(k):
        bonus = max(Q(0), Q(w,30)-Q(k,2))**2/R
        return (v+bonus-d*(1-m+w*RHO_HI))/(m-k)
    return 1-d+max(0,min(map(extra,range(m))))


def main():
    print('lens intervals',check_lens(MIDDLE))
    for w,m,n in [(29,9,29),(30,9,30),(30,9,29),(30,9,28),
                  (30,9,27),(33,10,30),(36,11,30)]:
        a = bound(w,m,3*w-2*n)
        print(w,m,n, int(10**6*a), ceil(a*S/F.hi))
    a = interval(800886)/10**6
    assert bound(30,9,30)*S > a.hi
    for r in (pi/90,asin(interval(1)/3)/4,pi/24,pi/12):
        print('distance', (2*r*180/pi).hi/S,'counts',stats(a,r))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
