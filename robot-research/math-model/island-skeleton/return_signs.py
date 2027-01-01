"""Positive coefficient checks for the six inequalities of 064zl."""

from sympy import Poly, Rational, factor, fraction, symbols

m, t, u, x, y, h = symbols("m t u x y h")
L = 1 + u**2
W = L + m*t
Z = L*(m+t)/m
alpha = t/W
j = t*(L+m*u)/W
R = m*(m*L + t + u**3)/(m*(1+2*u**2) + t*L)
checks = 0


def positive(expr, *, new_t, new_u, new_m):
    global checks
    expr = expr.subs(t, new_t).subs({m: new_m, u: new_u})
    num, den = fraction(factor(expr))
    counts = []
    for part in (num, den):
        p = Poly(part, x, y, h, domain="QQ")
        assert p.coeff_monomial(1) > 0
        assert min(p.coeffs()) > 0
        counts.append(len(p.terms()))
    checks += 1
    print(checks, *counts)


# 0 < t < u with m >= 1. In cases 1 and 2, t itself is
# positive, so check the polynomial in t without translating it.
for r in (m, R):
    f = Z*(r-alpha) - (1+alpha*u)*r
    g = factor(f.subs({m: 1+x, u: t+y}))
    for part in fraction(g):
        p = Poly(part, x, y, t, domain="QQ")
        assert min(p.coeffs()) > 0
        assert any(ex[0] == ex[1] == 0 for ex in p.monoms())
    checks += 1
    print(checks, *(len(Poly(p, x, y, t).terms()) for p in fraction(g)))

positive(Z*(u-alpha) - (1+alpha*u)*t, new_t=u/(1+h),
         new_u=Rational(27, 40)+y, new_m=1+x)

# u < t <= u + 1/(2+2*u), with m >= 4/3.
positive(R-j, new_t=u+1/(2+2*u), new_u=Rational(4, 5)/(1+y),
         new_m=Rational(4, 3)+x)
for f in (u**2*R+u-t, Z*(R-alpha) - (1+alpha*u)*(R+t-u)):
    positive(f, new_t=u+1/((2+2*u)*(1+h)),
             new_u=Rational(4, 5)+y, new_m=Rational(4, 3)+x)
assert checks == 6
