# The first nongeometric parity relations of weights three and four

**Theorem, computer-assisted.** Work with distinct real
rays in dimension three. A set of rays is a **boundary**
if it consists of the rays occurring oddly often in a list
of distinct orthogonal triples. Equivalently its indicator
vector belongs to the binary incidence row space.

Call a boundary of size three geometric if it is itself
a basis. Call one of size four geometric if it is the
symmetric difference of two geometric bases meeting in one
ray of the ambient set. These definitions allow unlisted
bases. The first exceptions are as follows.

| Boundary size | Fewest rays for a nongeometric example | Bases in a witness | Placement up to rotation and relabelling |
|---:|---:|---:|:---|
| 3 | 18 | 11 | Unique |
| 4 | 17 | 10 | One-parameter family |

Both minima have **unique incidence patterns**. The first
comes from one special parameter in the second, where two
boundary rays become perpendicular. Completing them gives
a rigid triple of terminals. If ρ > 1 is the real root of
ρ³−ρ−1 = 0, the absolute unit dot product of every two of
these terminals is

    2/ρ³ = 0.860319418… .

Across all zero-one colourings the terminal values range
over all odd-parity triples, each exactly three times.

## 1. Why the boundary rays are separated

Suppose a nongeometric boundary of size b = 3 or 4 occurs
on at most 18 rays. First take a witness using as few
bases as possible among **all** such exceptions on this
ambient set. A nonempty boundary of size one or two is
impossible by [057zzay](057zzay-binary-pair.md).

No listed basis can contain two boundary rays. Indeed
deleting it would give a boundary of size at most three.
An empty result would mean the original boundary was the
basis itself. A geometric triple would show the original
four rays were the symmetric difference of two bases,
and a nongeometric triple contradicts minimality.

Nor can two boundary rays x,y have a common mate u in
the listed bases. Write these bases as (x,u,v), (y,u,w).
Deleting both replaces x,y by the distinct nonboundary
rays v,w. A geometric result would put the new boundary
in the plane through v,w, which is u⊥. In either geometric
case v needs a perpendicular partner in that plane among
the new boundary rays. Its only possible partner there is x,
which was removed.

Now each boundary ray is private, meaning it occurs once.
Indeed all its mates have multiplicity at least two, so
multiplicity at least three would require 1+6·3 = 19
rays by [057zzam §1](057zzam-minimum-even-bases.md).
Each other ray has at most one private mate by separation.
Thus multiplicity four would require 1+6·4−2 = 23 rays,
again impossible. Every nonboundary ray occurs twice.

As in 057zzay, the incidence graph on bases and the
nonboundary rays has minimum degree two and no cycle
shorter than ten. Hence the number t of bases is at
least five. The number of used rays equals (3t+b)/2.

## 2. Through seventeen rays

Take n ≤ 17. The [checker](prism.py) enumerates the
following cases. Use the graph on bases, with one edge
per repeated ray. Precisely b distinguished vertices
have degree two, the others degree three. There are no
edges between distinguished vertices by separation. The
graph has girth at least five, so new edges require
current distance at least four. Fill the first deficient
vertex each time, using just the first indistinguishable
isolated vertex when choosing a new unmarked neighbour.

| t | b | Lists checked, allowing repeats | Result |
|---:|---:|---:|:---|
| 5,7 | 3 | 0 | Empty |
| 9 | 3 | 4 | All fail path signs |
| 6 | 4 | 0 | Empty |
| 8 | 4 | 8 | All fail path signs |
| 10 | 4 | 160 | 48 fail path signs, 64 fail polynomials, 48 copies of the prism |

The sign and polynomial checks are exactly those of
[057zzay §§3–4](057zzay-binary-pair.md). Recognition of
the remaining graph checks for an explicit relabelling.
The bases, with the letters A through G for 10 through 16,
are

    045 167 2AD 3BF 46G 589 78C 9AB CDE EFG.              (1)

The first four contain the four private rays 0,1,2,3.
Suppress their degree-two vertices in the graph on bases
to recover the triangular prism. The vertices 46G,589,78C
give one triangle and 9AB,CDE,EFG the other.

## 3. All real placements of the prism

Take 0,4,5 as the coordinate axes. Then

    6 = (1,0,a),       8 = (1,b,0).

Both parameters are nonzero and can be taken positive
by axis signs. Recover every other ray in order by
ordinary cross products. Each line below gives the
new label followed by the two inputs.

    G 4 6       9 5 8       7 6 8       C 7 8       1 6 7
    E C G       D C E       F E G       A 9 D       B 9 A
    2 A D       3 B F

Without removing common factors, the required dot product
of B and F is

    −a(1+b²)(a²b²+a²+b²)(a²b⁴+a²b²−a²+b⁴+b²).

Therefore, with u = b², we must have

    u > 0,       u+u² < 1,       a² = (u+u²)/(1−u−u²).      (2)

Every such choice works. No extra perpendicularities occur
except for one pair **0,3** at the unique positive root of

    P(u) = u³ + 3u² + 2u − 1.                               (3)

Here is how the exact arithmetic in the checker establishes
sufficiency and covers the whole interval. In each polynomial
of interest every term has the same exponent parities in a,b.
Discard the common single factors a or b from odd exponents.
Substitute (2) and clear the positive denominator. Perform
this separately for every component of every cross product
and for each dot product. The common divisor of the three
reduced components of each cross product is nonzero and
factors over the following list up to a nonzero constant,

    u,   u+1,   u+2,   2u+3,   u³+u²−2u−1,
    2u²+4u+1,   u³+2u²+u+1.

All are strictly positive in (2) except the fifth, strictly
negative since u(u+u²) < u. This proves pairwise distinctness
and nonvanishing. The dot products on (1) vanish. Every other
reduced dot product factors over the same list, with one
additional factor P precisely for 0,3. There is consequently
no further basis, even at the special root, since 0 and 3
have no common listed neighbour.

Thus 0,1,2,3 give a nongeometric boundary for every
parameter. There cannot be another one of size at most four
on this set. A smaller witness would contradict §2 and a
witness using all the bases has the same boundary. This also
settles arbitrary witnesses on n ≤ 17, since a minimal one
already uses the whole list of geometric bases.

## 4. The rigid three-terminal extension

For a nongeometric triple through 18 rays minimise t among
nongeometric **triples**. Section 1 applies unchanged, since
its deletions for b = 3 either reduce the boundary below
three or preserve size three. By §2 this requires 18 rays.
Thus there are eleven bases, three private rays and fifteen
twofold rays.

Delete the basis of any private ray x and remove x. The
remaining boundary is the other two private rays and the
two mates of x. This is a nongeometric quadruple, since
its last pair is perpendicular and their only common
normal x is missing from the remaining set. Hence the
seventeen rays are (1). Their boundary must contain an
extra perpendicular pair. By §3 this is exactly 0,3,
with u the root of (3). The root is unique by strict
increase, and lies in (0,1/2), inside (2).

Add H = 0 × 3, using ray labels, and the basis 03H.
The new boundary is 1,2,H. The checker verifies distinctness,
all perpendicularities and the terminal overlaps by reducing
polynomials as in §3 and then modulo P. This is exact since
the monic cubic P has neither 1 nor −1 as a root, hence is
irreducible over the rationals. The only perpendicularities
are those of the eleven bases. For terminal representatives
x,y the checked identity is

    (1+u)⁶(x·y)² = 4(x·x)(y·y).

Now ρ = 1+u satisfies ρ³−ρ−1 = 0. The terminal triple
is nongeometric as claimed. Again a minimal witness uses all
the geometric bases, so the classification also applies to
arbitrary witnesses on 18 rays for a nongeometric triple.

## 5. Reproduction

Run `python3 prism.py` in this directory with assertions
enabled. The script imports the sign and polynomial
utilities from [binary_pair.py](binary_pair.py).
It also checks the colourings by branching in the first
basis still unmet, respecting all perpendicular pairs.
The generic seventeen-ray family has all eight even
terminal patterns and fifteen colourings. At (3) the
extra pair leaves twelve colourings. Adding its unique
completion H gives the same twelve, now three per
odd-parity terminal triple.
