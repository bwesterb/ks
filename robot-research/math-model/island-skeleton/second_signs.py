"""Positive polynomial certificates in 064zn. Run with assertions enabled."""

from sympy import Poly, Rational, factor, fraction, symbols

u, t, M, T, y, x, k, d = symbols("u t M T y x k d")
L = 1 + u*u
z = M + u
P = M*t/(L+M*t)
j = P*(u+L/M)
w = u + L/M
h = L/t - u
rho = 1 + M/t
U = 1 + L*(1+z*z)/(M*t)
delta = U*(M-P/z)*z - rho*(M*w+P/z*h)
count = 0


def positive(expr):
    global count
    sizes = []
    for part in fraction(factor(expr)):
        p = Poly(part, x, k, d, domain="QQ")
        assert p.coeff_monomial(1) > 0
        assert min(p.coeffs()) > 0
        sizes.append(len(p.terms()))
    count += 1
    print(count, *sizes, flush=True)


a = Rational(5, 4)
positive((U*j-z).subs({M: (u+a)/(1+x), t: u+1/(2+2*k)}).subs(u, d))
positive(delta.subs({M: u+a+x, t: u+1/(2+2*k)}).subs(u, d))
v = 1/((1+x)*(a+d))
positive(delta.subs({u: -v, M: a+d+v, t: 1/(2+2*k)}))

R = u+y
P = R*T/(L+R*T)
Z = L*(R+T)/R
U = 1 + L*(1+y*y)/(R*T)
rho = 1 + R/T
H0 = L/T+u
n1 = R*U/(U+rho*u*H0)
n2 = R*y/(y+rho*u)
n0 = (Z*P+R*T)/(Z*y-R)
y0 = 2*u + 3/(2*u)
positive((1-P*u*(y-(1-P)*u)).subs({y: y0, T: 5*u/(20*u*u+4)}).subs(u, 1+x))

# Factor before the substitutions and check each part separately.
for value in (n1-n0, n2-n0):
    for part in fraction(factor(value)):
        positive(part.subs({y: y0+d, T: 1/(4*u*(1+k))}).subs(u, Rational(6,5)+x))

assert count == 8
