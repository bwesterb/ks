"""Interval-arithmetic (mpmath iv) upper bounds for the two constants without a supremum:
   Z(t1,t3) = P(a base offers nothing) = (6/pi) int_{1/sqrt 3}^{sqrt t1} max(0, pi/2 - 2 max(d1(s), d2(s))) du,  s = u^2,
   q(t1)    = P(x_a > t1, x_c > t1)    = (2/pi) int_{sqrt t1}^{sqrt(1-t1)} acos sqrt(t1/(1-s)) du,
with d1(s) = acos sqrt(s/(1-s)) (decreasing), d2(s) = asin sqrt(t3/(1-s)) (increasing).  On each subinterval the
integrand is bounded above by monotonicity; all arithmetic is outward-rounded.  q is compared with the closed form."""
import sys
from fractions import Fraction
from mpmath import iv, mp, mpf
iv.dps = 30
def F(x): return iv.mpf(x.numerator) / iv.mpf(x.denominator)
def up(x): return mpf(x.b)
def lowr(x): return mpf(x.a)
def acos_(r):                    # r an interval inside [0,1]; acos r = atan2(sqrt(1-r^2), r)
    w = 1 - r * r; w = iv.mpf([max(lowr(w), 0), max(up(w), 0)]); return iv.atan2(iv.sqrt(w), r)
def Zq(t1, t3, N):
    T1, T3 = F(t1), F(t3); pi = iv.pi
    a, b = iv.sqrt(iv.mpf(1) / 3), iv.sqrt(T1); h = (b - a) / N; tot = iv.mpf(0)
    pts = [a + h * k for k in range(N + 1)]; pts[0] = iv.mpf(lowr(a)); pts[-1] = iv.mpf(up(b))
    def d1(s):                               # s an interval; argument clipped to [0,1]
        r = iv.sqrt(s / (1 - s)); r = iv.mpf([min(lowr(r), 1), min(up(r), 1)]); return acos_(r)
    def d2(s): r = iv.sqrt(T3 / (1 - s)); return iv.atan2(r, iv.sqrt(1 - r * r))
    for k in range(N):
        lo, hi = iv.mpf(lowr(pts[k])), iv.mpf(up(pts[k + 1]))          # subinterval [lo, hi] (covering)
        slo, shi = lo * lo, hi * hi
        m1, m2 = lowr(d1(shi)), lowr(d2(slo))                           # lower bounds of d1, d2 on the subinterval
        L = pi / 2 - 2 * iv.mpf(max(m1, m2))
        if up(L) > 0: tot += iv.mpf(up(L)) * (hi - lo)
    Z = up(6 / pi * tot)
    a, b = iv.sqrt(T1), iv.sqrt(1 - T1); h = (b - a) / N; tot = iv.mpf(0)
    pts = [a + h * k for k in range(N + 1)]; pts[0] = iv.mpf(lowr(a)); pts[-1] = iv.mpf(up(b))
    for k in range(N):
        lo, hi = iv.mpf(lowr(pts[k])), iv.mpf(up(pts[k + 1]))
        r = iv.sqrt(T1 / (1 - lo * lo)); r = iv.mpf(min(lowr(r), 1))    # smallest argument -> largest acos
        tot += iv.mpf(up(acos_(r))) * (hi - lo)
    return Z, up(2 / pi * tot)
if __name__ == "__main__":
    t1, t3, N = Fraction(sys.argv[1]), Fraction(sys.argv[2]), int(sys.argv[3])
    Z, q = Zq(t1, t3, N)
    print(f"t1 = {t1}, t3 = {t3}, {N} subintervals:  Z <= {mp.nstr(Z, 12)}   q(t1) <= {mp.nstr(q, 12)}")
    sys.path.insert(0, "/home/claude/ks-results/agents/p6")
    from cert import q_iv
    qc = q_iv(t1); print("closed form q(t1) in", qc)
