"""107n. Three alternating projection chains when a sign is missing.

Run with assertions. Symbolic elimination uses SymPy over the rationals.
A specialization of the surviving algebraic parameters certifies each
set of nonzero dot products used in a colouring.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor


@dataclass(frozen=True)
class Chain:
    axis: str
    j: int
    tag: str
    ends: tuple = ()


def first_axis(j):
    if j == 3:
        yield Chain("A", j, "O", (0, 1))
    else:
        yield Chain("A", j, "P")
        yield Chain("A", j, "Fv", (0, 2))
        if j == 4:
            yield Chain("A", j, "Fu", (0, 1))


def other_axis(axis, j):
    if j % 2:
        yield Chain(axis, j, "P")
    # Bits 2 and 1 switch u and v respectively. At C exchange the roles.
    tags = {1: {"D": 2}, 2: {"M": 1, "U": 1, "L": 2},
            3: {"D": 2, "B": 2, "O": 1}}
    for tag, bit in tags[j].items():
        if axis == "C":
            bit = 3 - bit
        for i in range(4):
            # For L and O put the matched end first. Otherwise either order.
            if tag in ("L", "O") or i < (i ^ bit):
                yield Chain(axis, j, tag, (i, i ^ bit))


def cases():
    for a, b, c in product(range(2, 5), range(1, 4), range(1, 4)):
        total = a + b + c
        if total > 6:
            continue
        for chains in product(first_axis(a), other_axis("B", b), other_axis("C", c)):
            used = set().union(*(chain.ends for chain in chains))
            if not used or len(used) > 8 - total:
                continue
            # Independently interchange the labels in each parameter pair.
            if 0 not in used:
                continue
            yield chains


def name(chains):
    return "_".join(str(c.j) + c.tag + "".join(map(str, c.ends)) for c in chains)


p, r, x, y = sp.symbols("p r x y")
q = 1 - p


def first_equations(chain):
    P, Q = p + r*q, q + r*p
    D = r/(P*Q)
    k = (chain.j + 1)//2
    if chain.tag == "P":
        return [(0, r - p*P*(1-r) if chain.j == 2 else P - D**k)]
    if chain.tag == "Fu":
        return [(y, 1), (x, (P - r*D**k)/(P*(r - P*D**k)))]
    if chain.tag == "Fv":
        return [(x, 1), (y, (1 - P*D**k)/(r*(1 - D**k/P)))]
    assert chain.tag == "O"
    return [(y, 1/(1+D)), (x, (1 - Q*D**2)/(r - P*D**2))]


def other_equations(chain):
    i = chain.ends[0] if chain.ends else 0
    X, Y = (1/x if i & 2 else x), (1/y if i & 1 else y)
    P, Q = p, q
    if chain.axis == "C":
        P, Q, X, Y = q, p, Y, X
    M, L = 1 + P*X, 1 + P/X
    D = Q**2/(M*L)

    def set_value(Z, value):
        value = sp.sympify(value)
        return (Z, value) if Z in (x, y) else (1/Z, 1/value)

    if chain.tag == "P":
        return [(r, D**((chain.j+1)//2))]
    if chain.tag in ("B", "D"):
        a, b = (chain.j+1)//2, (chain.j-1)//2
        if chain.tag == "B":
            a, b = b, a
        D = (Q/(1+P))**2
        return [set_value(X, 1), set_value(Y, (r - D**a)/(1 - r*D**b))]
    if chain.tag in ("M", "U"):
        if chain.tag == "M":
            value = (1 - M*D/Q)/(1 - Q*D/M)
        else:
            value = (1 - Q*D/L)/(1 - L*D/Q)
        return [set_value(Y, 1), (r, value/X)]
    if chain.tag == "L":
        return [set_value(Y, (r-D)/(1-r*D)), (0, X - (1 - M*D/Q)/(1 - Q*D/M))]
    assert chain.tag == "O"
    return [set_value(Y, 1/(1+D)), (r, (1 - M*D**2/Q)/(1 - L*D**2/Q)/X)]


def bivariate(chains):
    a, b, c = chains
    terms = first_equations(a) + other_equations(b) + other_equations(c)
    # Choose one interior-end chain to specify two variables.
    if a.tag != "P":
        i = 0
    elif b.tag in ("D", "B"):
        i = 1
    elif c.tag in ("D", "B"):
        i = 1 + len(other_equations(b))
    elif b.tag != "P":
        i = 1
    else:
        i = 1 + len(other_equations(b))
    first, second = terms.pop(i), terms.pop(i)
    if not second[0]:
        # In row L, P X² + 2(1-P)X − 1 = 0.
        hit, z, bit = (b, x, 2) if b.tag == "L" else (c, y, 1)
        assert hit.tag == "L"
        X = 1/z if hit.ends[0] & bit else z
        P = (1-2*X)/(X**2-2*X)
        second = first
        first = (p, P if b.tag == "L" else 1-P)
    assert first[0] and second[0] and first[0] != second[0]
    sub = {first[0]: sp.factor(first[1])}
    sub[second[0]] = sp.factor(sp.sympify(second[1]).subs(sub))
    assert all(not set(z.free_symbols) & set(sub) for z in sub.values())
    v = next(t for t in (r, x, y) if t not in sub)
    u = next(t for t in (p, x, y) if t not in sub and t != v)
    return (u, v), sub, [sp.factor(t - z).subs(sub) for t, z in terms]


@lru_cache(None)
def possible(z):
    """After mapping the open unit intervals to positive inputs, test signs."""
    if not z.free_symbols:
        return False
    variables = tuple(sorted(z.free_symbols, key=str))
    f = sp.Poly(z, *variables)
    degree = f.degree_list()
    h = 0
    for powers, coefficient in f.terms():
        term = coefficient
        for i, exponent in enumerate(powers):
            term *= variables[i]**exponent
            if variables[i] in (p, r):
                term *= (1 + variables[i])**(degree[i] - exponent)
        h += term
    coefficients = sp.Poly(h, *variables).coeffs()
    return min(coefficients) < 0 < max(coefficients)


def candidates(chains):
    (u, v), sub, terms = bivariate(chains)
    choices = []
    for z in terms:
        numerator = sp.cancel(sp.together(z)).as_numer_denom()[0]
        if not numerator:
            continue
        factors = tuple(f for f, _ in sp.factor_list(numerator)[1] if possible(f))
        if not factors:
            return
        if factors not in choices:
            choices.append(factors)
    for system in product(*choices):
        eliminant = sp.S.Zero
        selected = tuple(dict.fromkeys(system))
        for a in selected:
            if not a.has(v):
                eliminant = sp.gcd(eliminant, a)
        for a, b in combinations(selected, 2):
            if a.has(v) and b.has(v):
                eliminant = sp.gcd(eliminant, sp.resultant(a, b, v))
        assert eliminant and not eliminant.has(v)
        for f, _ in sp.factor_list(eliminant)[1]:
            if f == u or (u == p and f == u-1):
                continue
            if sp.Poly(f, u).count_roots(0, 1 if u == p else sp.oo):
                yield (u, v), sub, selected, f


class Field:
    """Q[u]/(f). Polynomials in v use lists in increasing degree."""
    def __init__(self, u, v, f):
        self.u, self.v = u, v
        self.f = self.constant(f)
        assert self.f.is_irreducible

    def constant(self, a):
        return sp.Poly(a, self.u, domain=sp.QQ)

    def reduce(self, a):
        return a.rem(self.f)

    def monic(self, coefficients):
        while coefficients and coefficients[-1].is_zero:
            coefficients.pop()
        if not coefficients:
            return []
        scale = coefficients[-1].invert(self.f)
        return [self.reduce(c*scale) for c in coefficients]

    def gcd(self, a, b):
        if not b:
            return a
        while len(a) >= len(b):
            factor = a[-1]
            shift = len(a) - len(b)
            for i, value in enumerate(b):
                a[shift+i] = self.reduce(a[shift+i] - factor*value)
            assert a[-1].is_zero
            while a and a[-1].is_zero:
                a.pop()
        return self.gcd(b, self.monic(a))

    def solve(self, system):
        d = []
        for term in system:
            coefficients = sp.Poly(term, self.v).all_coeffs()
            row = [self.reduce(self.constant(k)) for k in reversed(coefficients)]
            d = self.gcd(d, self.monic(row))
        return d

    def evaluate(self, expression, value):
        def read(poly):
            z = self.constant(0)
            for k in sp.Poly(poly, self.v).all_coeffs():
                z = self.reduce(z*value + self.constant(k))
            return z

        a, b = sp.sympify(expression).as_numer_denom()
        denominator = read(b)
        if denominator.is_zero:
            return None
        return self.reduce(read(a)*denominator.invert(self.f))


def points(inputs, first=True):
    for (u, v), sub, system, f in inputs:
        field = Field(u, v, f)
        d = field.solve(system)
        if len(d) == 1:
            continue
        if len(d) != 2:
            # At several possible v values eliminate u instead.
            assert first
            eliminant = sp.S.Zero
            for z in system:
                eliminant = sp.gcd(eliminant, sp.resultant(f, z, u))
            assert eliminant and not eliminant.has(u)
            flipped = [((v, u), sub, system+(f,), factor)
                       for factor, _ in sp.factor_list(eliminant)[1] if possible(factor)]
            yield from points(flipped, False)
            continue
        value = -d[0]
        assert all(field.evaluate(t, value).is_zero for t in system)
        known = {u: field.reduce(field.constant(u)), v: value}
        known.update({k: field.evaluate(t, value) for k, t in sub.items()})
        data = tuple(known[z] for z in (p, r, x, y))
        if any(a is None or a.is_zero for a in data):
            continue
        if any(a == field.constant(1) for a in data[:2]):
            continue
        yield f, data


def specialize(f, data):
    """Find a degree-one reduction at which k² = rxy has a nonzero root."""
    variable, = f.free_symbols
    poly = sp.Poly(f, variable, domain=sp.ZZ)
    coefficients = list(map(int, poly.all_coeffs()))
    m = 1_000_000_007
    for _ in range(120):
        m = int(sp.nextprime(m + 37))
        if coefficients[0] % m == 0:
            continue
        assert all(m % j for j in range(2, isqrt(m)+1))
        if any(int(a.q) % m == 0 for u in data for a in u.all_coeffs()):
            continue
        _, factors = gf_factor([ZZ(k % m) for k in coefficients], m, ZZ)
        roots = sorted(-int(t[1]) % m for t, _ in factors if len(t) == 2)
        for alpha in roots:
            assert poly.eval(alpha) % m == 0
            values = [u.eval(alpha) for u in data]
            a, b, c, d = [int(u.p)*pow(int(u.q), -1, m) % m for u in values]
            if a in (0, 1) or b in (0, 1) or min(c, d) == 0:
                continue
            square = b*c*d % m
            if pow(square, (m-1)//2, m) == 1:
                k = int(sp.sqrt_mod(square, m))
                assert k*k % m == square
                return m, alpha, (a, b, c, d, k)
    raise AssertionError("no suitable reduction")


CENTRES = "AaBbCc0123"


def pool(chains, m, values):
    """Use scaled homogeneous coordinates, with metric (1, qy, px)."""
    p, r, x, y, k = values
    q = (1-p) % m
    px, qy = p*x % m, q*y % m

    def inverse(a):
        return pow(a, -1, m)

    def dot(u, v):
        return (u[0]*v[0] + u[1]*v[1]*qy + u[2]*v[2]*px) % m

    def cross(u, v):
        X, Y, Z = u
        a, b, c = v
        return ((Y*c-Z*b) % m, (Z*a-X*c)*inverse(qy) % m, (X*b-Y*a)*inverse(px) % m)

    a = k*q*inverse(px) % m
    rays = {"X": (1, 0, 0), "Y": (0, 1, 0), "Z": (0, 0, 1),
            "A": (0, 1, a), "a": (0, 1, a*inverse(r) % m),
            "B": (px, 0, 1), "b": (-p, 0, 1),
            "C": (q, 1, 0), "c": (qy, -1, 0)}
    for i in range(4):
        U = 1 if i < 2 else -inverse(x)
        V = 1 if not i & 1 else -inverse(y)
        rays[str(i)] = ((1-k*U*V) % m, (V+k*U*inverse(y)) % m, (-U-k*V*inverse(x)) % m)

    triples = [("X", "Y", "Z")]
    for chain in chains:
        axis = chain.axis
        normal = axis + axis.lower()
        start = 0
        if chain.tag == "P":
            u, v = {"A": "Bb", "B": "aa", "C": "AA"}[axis]
        else:
            u, v = map(str, chain.ends)
            if axis != "A":
                start = (int(u) >> int(axis == "B")) & 1
                start ^= (chain.tag in ("U", "D")) ^ (axis == "C")
        arrived = rays[u]
        for j in range(chain.j+1):
            t = normal[start ^ (j & 1)]
            i1, i2 = axis + str(2*j), axis + str(2*j+1)
            rays[i1] = cross(arrived, rays[t])
            rays[i2] = cross(rays[t], rays[i1])
            triples.append((t, i1, i2))
            arrived = rays[i2]
        assert dot(arrived, rays[v]) == 0

    # Every remaining met basis with a blocked leaf is among these.
    for u, v in combinations(CENTRES, 2):
        t = "n" + u + v
        rays[t] = cross(rays[u], rays[v])
        for a, b in ((u, v), (v, u)):
            w = "p" + a + b
            rays[w] = cross(rays[a], rays[t])
            triples.append((a, t, w))
    names = list(rays)
    index = {n: i for i, n in enumerate(names)}
    assert all(dot(w, w) for w in rays.values())
    assert all(not dot(rays[a], rays[b]) for row in triples for a, b in combinations(row, 2))
    terms = [sum(1 << index[u] for u in row) for row in triples]

    def neighbours(u):
        return sum(1 << j for j, v in enumerate(rays.values()) if not dot(u, v))

    adj = [neighbours(v) for v in rays.values()]

    def solve(chosen, blocked, left):
        if not left:
            return chosen
        options = min((t & ~blocked for t in left), key=int.bit_count)
        while options:
            v = options & -options
            options ^= v
            answer = solve(chosen | v, blocked | adj[v.bit_length()-1],
                           [t for t in left if not t & v])
            if answer:
                return answer
        return 0

    def force(wanted, s=None, c=None):
        """For an anchored extra basis allow any of its three choices."""
        forced = sum(1 << index[n] for n in wanted)
        blocked = 0
        for n in wanted:
            blocked |= adj[index[n]]
        if blocked & forced:
            return False
        left = [v for v in terms if not v & forced]
        if s is None:
            answer = solve(forced, blocked, left)
            if not answer:
                return False
        else:
            # The centre s alone did not work in the preceding force test.
            u = cross(rays[s], rays[c])
            v = cross(rays[s], u)
            for leaf in (u, v):
                if not dot(leaf, leaf):
                    continue
                ban = neighbours(leaf)
                if ban & forced:
                    continue
                answer = solve(forced, blocked | ban, left)
                if answer:
                    assert not answer & ban
                    break
            else:
                return False
        # Independently check the witness returned by the search.
        assert forced & answer == forced
        assert all((answer & t).bit_count() == 1 for t in terms)
        ones = [ray for i, ray in enumerate(rays.values()) if answer >> i & 1]
        assert all(dot(u, v) for u, v in combinations(ones, 2))
        return True

    return [n for n in names if n not in CENTRES], force


def audit(chains, f, data, counts):
    prime, alpha, values = specialize(f, data)
    anchors, force = pool(chains, prime, values)
    used = set().union(*(chain.ends for chain in chains))
    J = sum(chain.j for chain in chains)
    assert 4 <= J <= 6 and len(used) >= 2
    failed = []
    for k in range(4):
        for wanted in combinations(CENTRES, k):
            h = len(used | {int(z) for z in wanted if z.isdigit()})
            blockers = sum(not z.isdigit() for z in wanted)
            if h + J > 8:
                continue
            # Bound how many remaining bases can have two free leaves.
            limit = max((31 - (11 + h + J + t) for t in range(11, 15)
                         if t - 4 - J >= h + blockers), default=-1)
            if k > limit:
                continue
            counts["force"] += 1
            if force(wanted):
                continue
            failed.append("".join(wanted))
            assert k >= 2 and k == limit
            # Then all of those bases have different centres. Since the
            # system is generated, one has a leaf perpendicular to an
            # anchor outside them other than its own centre.
            for j, centre in enumerate(wanted):
                for anchor in anchors:
                    counts["anchors"] += 1
                    assert force(wanted[:j] + wanted[j+1:], centre, anchor)
    counts["second"] += len(failed)
    print(name(chains), sp.total_degree(f), prime, alpha, *failed, flush=True)


def main():
    counts = Counter()
    for chains in cases():
        counts["cases"] += 1
        for f, data in points(candidates(chains)):
            counts["representations"] += 1
            audit(chains, f, data, counts)
    print(counts)


if __name__ == "__main__":
    main()
