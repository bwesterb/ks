"""Polynomial margins for the conic case of five selections. Run with assertions."""
from sympy import ZZ
from sympy.polys.rings import ring


def positive(name, polynomial):
    assert polynomial.get((0, 0, 0, 0), 0) > 0, name
    assert all(c > 0 for c in polynomial.values()), name
    print(name, len(polynomial), flush=True)


def gap():
    # r = s², n = (l-1)/(1+r), V = l*a/s, U = b/s
    R, r, n, v, w = ring('r n v w', ZZ)
    l = 1+n*(1+r)
    m = 1+n
    V = m+l*v
    U = m+w
    N = (l**2+V**2*r)*(1+U**2*r) + n*l*(l-r*V)*(1-r*U)
    Y = n*r*l*(l+V)*(1+U)
    A = 2*N*l - n*r**2*(V+l*U)*(l+V)*(1+U)
    B = N*l**2+(Y+N)*m*r-(V+l*U)*Y*r-n*r**3*V*U*(l+V)*(1+U)
    positive('gap-linear', A - (n**4+n**3)*(1-r*v)**2)
    positive('gap-constant', B - (n**5+n**4)*(1-r*v)**2)


def margins():
    # r = s², V = a/s, U = b/s. These are positive-denominator
    # multiples of the inequalities in the note.
    R, r, l, V, U = ring('r l V U', ZZ)
    def C(t):
        return (1-t*r)*(l-t*r)+r*(1+t)**2
    Fa, Ga = 1+r*V**2, l+r*V**2
    Fb, Gb = 1+r*U**2, l+r*U**2
    d = U-V
    F = C(V)*(r*U**2*Fa+Ga)*d - (l-1)*(r*d+1+r*U*V)*(1+U)*Fa
    G = C(U)*Ga*Fa - (l-1)*r*(1+V)*d*(U*r*Fa-Ga)
    H = Gb*d - Fb*(1+r*U*V)
    # V0 = A/B is the value of V at qhs = 1.
    A, B = U*Gb-Fb, Gb+r*U*Fb
    d0 = U*B-A
    h, k = B+r*U*A, l*B+r*U*A
    I = r*U*A-B
    J = (h*U*Gb-Fb*d0)*(l*r+1) - (1+r)*(Fb*k+r*U*d0*Gb)
    return F, G, H, I, J


def substitute(polynomial, fractions):
    # Clear one power of the positive denominator per degree.
    powers = []
    for (x, y), degree in zip(fractions, polynomial.degrees()):
        powers.append([x**i*y**(degree-i) for i in range(degree+1)])
    result = 0
    for monomial, coefficient in polynomial.items():
        term = coefficient
        for table, index in zip(powers, monomial):
            term *= table[index]
        result += term
    return result


def remaining():
    F, G, H, I, J = margins()
    R, t, u, v, w = ring('t u v w', ZZ)
    one = R.one
    # Include the common boundary r = 1 explicitly for H.
    positive('H-boundary', substitute(H, [(one, one), (5+u, one),
                      (6+u, 2*(5+u)*(1+v)), (6+u+2*w, 2*one)]))
    for case, (r, d, l, e) in enumerate([
        (t, 1+t, 5+u, one),
        (4+9*t, 4+4*t, 5+u, one),
        (9+4*t, 4*one, (9+4*t)**2+16*u, 16*one),
    ]):
        # r/d and l/e now denote the r,l of margins().
        x, y = l*d+r*e, e*(d+r)
        fractions = [(r, d), (l, e), (x, (d+r)*l*(1+v)), (x+w*y, y)]
        for name, P in [('F', F), ('G', G)]+([('H', H)] if not case else [('I', I), ('J', J)]):
            positive(name+str(case), substitute(P, fractions))


if __name__ == '__main__':
    gap()
    remaining()
