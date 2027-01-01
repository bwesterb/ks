"""091s. Projection records with seven horizontal centres."""

from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path


# Natural logarithm and angle constants in the proof.
def exp_lower(x):
    return sum(x**i/factorial(i) for i in range(13))


def constants():
    # L(.347) is between .6322 and .6323. L(.306) is below .8189.
    x = F('.6322')
    assert exp_lower(x)+2*x**13/factorial(13) < F(653, 347)
    assert exp_lower(F('.6323')) > F(653, 347)
    assert exp_lower(F('.8189')) > F(694, 306)
    # Check the two endpoints of the lower line for acos(exp(-x)).
    for x in (F('.6322'), F('.7256')):
        t = F('.6381')+F('.589')*x
        c = sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(6))
        assert c*exp_lower(x) > 1


# Polynomial below tan from y' = 1+y^2, then integrate.
def tan_coefficients():
    v = [F(1)]
    for i in range(1, 7):
        v.append(sum(v[j]*v[i-1-j] for j in range(i))/(2*i+1))
    return v


TAN = tan_coefficients()


def tangent(x):
    terms = [v*x**(2*i+1) for i, v in enumerate(TAN)]
    slope = sum(terms)
    value = sum(v*x/(2*i+2) for i, v in enumerate(terms))
    return value-slope*x, slope


# Each case specifies the counts of labels in the three arcs, the
# record omissions to impose, and shared records to impose.
def cases():
    for m in ((1, 1, 5), (1, 2, 4), (1, 3, 3)):
        yield m, (), ()
    m = (2, 2, 3)
    for i in range(3):
        for j in range(7):
            if (i, j) not in ((0, 6), (2, 4)):
                yield m, ((i, j),), ()
    yield m, ((0, 6), (2, 4)), ()
    for i, j in combinations(range(3), 2):
        for k in range(7):
            if (i, j, k) not in ((0, 1, 4), (1, 2, 6)):
                yield m, (), ((i, j, k),)
    yield m, (), ((0, 1, 4), (1, 2, 6))
    yield m, ((0, 6),), ((0, 1, 4),)
    yield m, ((2, 4),), ((1, 2, 6),)


def gap(a, b):
    # Atomic pieces from position a to b on the projective circle.
    assert a != b
    return tuple(i % 10 for i in range(a, b if b > a else b+10))


def constraints(roots, labels, omit, shared):
    # Yield the RHS twice as a pair of height indices and the LHS
    # as a list of groups of atomic piece indices.
    split = {}
    for i, start in enumerate(roots):
        current = start
        path = []
        order = sorted(range(7), key=lambda k: (labels[k]-start) % 10)
        for k in order:
            if (i, k) in omit:
                continue
            path.append(gap(current, labels[k]))
            current = labels[k]
        path.append(gap(current, start))
        yield i, i, path
        for k in order:
            if (i, k) in omit:
                continue
            j = next(z for z, g in enumerate(path)
                     if (g[-1]+1) % 10 == labels[k])
            split[i, k] = path[:j+1], path[j+1:]
    for i, j, k in shared:
        before_i, after_i = split[i, k]
        before_j, after_j = split[j, k]
        sign_i = (i+(labels[k] < roots[i])) % 2
        sign_j = (j+(labels[k] < roots[j])) % 2
        if sign_i == sign_j:
            before_j, after_j = after_j, before_j
        yield i, j, before_i+before_j
        yield i, j, after_i+after_j


def check(case, row):
    m, omit, shared = case
    roots = (0, 1+m[0], 2+m[0]+m[1])
    labels = [i for i in range(10) if i not in roots]
    arcs = [gap(roots[i], roots[(i+1) % 3]) for i in range(3)]
    x, weights = row[:10], row[10:]
    assert min(row) >= 0
    fixed = F(0)
    coeff = [F(0)]*10
    costs = [F(0)]*3
    rows = constraints(roots, labels, omit, shared)
    for weight, (i, j, groups) in zip(weights, rows, strict=True):
        costs[i] += weight/2
        costs[j] += weight/2
        for indices in groups:
            c, t = tangent(sum(x[k] for k in indices))
            fixed += weight*c
            for k in indices:
                coeff[k] += weight*t
    # Minimise the affine bound over the subdivision of each arc.
    mu = [min(coeff[k] for k in arc) for arc in arcs]
    p = min(mu)
    fixed += p*F('3.1415')
    for i in range(3):
        d = mu[i]-p
        fixed += d*F('.6381')
        costs[i] -= d*F('.589')/2
        costs[(i+1) % 3] -= d*F('.589')/2
    # Maximise over the height simplex, using L >= .6322 when
    # the coefficient is negative.
    upper = sum(c*(F('.6323') if c >= 0 else F('.6322')) for c in costs)
    upper += F('.1867')*max(F(0), *costs)
    return fixed-upper


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    constants()
    path = Path(__file__).with_name('seven_tangents.txt')
    rows = [[F(int(t), 100000) for t in s.split()]
            for s in path.read_text().splitlines()]
    margins = [check(case, row) for case, row in zip(cases(), rows, strict=True)]
    assert len(margins) == 45
    assert min(margins) > F(1, 2000)
    print('exclusions', len(margins), 'minimum margin in millionths',
          min(margins)*10**6//1)
