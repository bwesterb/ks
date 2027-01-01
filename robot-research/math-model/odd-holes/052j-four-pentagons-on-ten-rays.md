# Four pentagons on ten rays

**Update.** [104b](../projective-incidences/104b-triangles-and-quadrilaterals.md)
now excludes the three edge counts in the table for real rays.
The inequality applies to abstract graphs without four-cycles
and to other edge counts with the term H retained.

Call an edge xy a **root** if four pentagons through it have
the following form. There are two neighbours a₁,a₂ of x
and two neighbours b₁,b₂ of y. Every aᵢ,bⱼ has a common
neighbour zᵢⱼ. All ten rays are distinct. The pentagons are

    x, aᵢ, zᵢⱼ, bⱼ, y, x.

**Theorem by hand.** In a family of n = 29 or 30 real rays
covered by bases with all degrees between 3 and 10 let A
be the number of roots. With m perpendicular pairs, T
geometric bases and H as in [052i](052i-pentagons-from-the-degrees.md),

    (n−15) A ≥ 2(111−n)m − 390n − 54T + 2H.                      (1)

These hypotheses hold for a ray-critical KS system at either
order by [030e](../active-extension/030e-nineteen-companions.md).
A private ray needs an extra neighbour since otherwise its
value can always be filled from the two mates.

| n | m | T = 12 | 13 | 14 | 15 | 16 | 17 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 74 | 13 | 9 | 5 | 2 | 0 | 0 |
| 30 | 77 | 9 | 5 | 2 | 0 | 0 | 0 |
| 30 | 78 | 20 | 16 | 12 | 9 | 5 | 2 |

Entries are lower bounds on the **number of distinct choices
of xy**, even after dropping H. They describe the graph
inequality, including the 29-ray twelve-base case already
excluded for KS by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
This gives a ten-ray starting configuration in the dense
cases. At smaller m the inequality can be vacuous.

## 1. The grid at an edge

Let d,e be the degrees of x,y and s be 0 if xy belongs
to a triangle and 1 otherwise. Take the neighbours of
each end, omitting the opposite end and any common
neighbour. The two lists have sizes

    p = d−2+s,       q = e−2+s.

No edge joins the lists since it would make a square.
For each pair across the lists record a cell if they have
a common neighbour. It is unique, outside both closed
neighbourhoods by the square restriction, and cannot be
used at another cell. The occupied cells are exactly the
pentagons through xy. Thus their number C(xy) satisfies

    C(xy) ≤ min(pq, n−d−e+1−s).

A root means a full two-by-two rectangle. In its absence
no two rows occur together in two columns. For column
sizes kⱼ this gives Σ binom(kⱼ,2) ≤ binom(p,2). Since
binom(k,2) ≥ ik−binom(i+1,2) at integer k, also require

    i C(xy) ≤ binom(p,2) + q binom(i+1,2)                        (2)

for i = 1,…,9 and with p,q interchanged.

## 2. Two short tables of charges

Give an edge end of degree d the charge Fₛ(d).

| s | d = 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | −14 | 24 | 44 | 62 | 76 | 90 | 104 | 118 |
| 1 | −21 | 15 | 41 | 56 | 75 | 92 | 107 | 121 |

For a vertex of multiplicity r, the following inequality
is immediate from the table, checking just r = 1 and
r = ⌊d/2⌋ by linearity.

    2r F₀(d) + (d−2r) F₁(d) − 2(d²+3dr−3r)
        ≥ −390 + 109d − 18r.                                      (3)

For each edge,

    4de − 2C(xy) ≥ Fₛ(d)+Fₛ(e) − (n−15)[xy is a root].             (4)

Use the two size bounds in §1 and, off the roots, the
integer bound (2). The arithmetic of (3) and (4) can be
checked with this complete loop.

~~~python
from itertools import combinations_with_replacement, product
D = range(3, 11)
F = [dict(zip(D, a)) for a in (
    [-14, 24, 44, 62, 76, 90, 104, 118],
    [-21, 15, 41, 56, 75, 92, 107, 121])]
for d in D:
    for r in (1, d//2):
        inc = 2*r*F[0][d] + (d-2*r)*F[1][d]
        assert inc - 2*(d*d+3*d*r-3*r) >= -390+109*d-18*r
for d, e in combinations_with_replacement(D, 2):
    for n, s in product((29, 30), (0, 1)):
        p, q = d-2+s, e-2+s
        b = min(p*q, n-d-e+1-s)
        rhs = F[s][d]+F[s][e]
        assert 4*d*e-2*b >= rhs-(n-15)
        for x, y in ((p, q), (q, p)):
            for i in range(1, 10):
                b = min(b, (x*(x-1)//2+y*i*(i+1)//2)//i)
        assert 4*d*e-2*b >= rhs
~~~

Sum (4), using Σ C(xy) = 5C, and subtract twice the
vertex costs d²+3dr−3r. By (2) of 052i the left side becomes
2(n−2)m−2H. Applying (3) on the right gives (1).

## 3. Geometry to use after choosing the root

Use x,y as the first two axes. Up to rescaling the ten rays
the four neighbours and four remaining rays have the form

    aᵢ = (0,1,−uᵢ),      bⱼ = (1,0,−vⱼ),
    zᵢⱼ = (vⱼ,uᵢ,1).

All parameters are nonzero and the values in each list are
distinct. Thus one may begin with four real parameters.
The two diagonal pairs of cells are perpendicular together
or neither is perpendicular, since both dot products are

    1 + u₁u₂ + v₁v₂.

This is the Petersen completion of [049q §1](../fields/049q-nineteen-fixed-vertices.md).
The grid itself need not have perpendicular diagonals.
If both diagonals are perpendicular, neither a₁,a₂ nor b₁,b₂
can be perpendicular. For a larger grid the same equation
shows that for each fixed unordered pair of rows the
corresponding pairs of different columns yielding a
perpendicularity form a matching. This last test applies
even if only two opposite cells of a rectangle are present.
