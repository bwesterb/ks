# Eight configurations and seven angles for equal bits

**Theorem, computer-assisted.** On at most 27 distinct real
rays in dimension three, suppose the binary sum of some
basis rows has support of size two. The set contains one
of exactly **eight** 25-ray configurations up to isometry.
Each has sixteen bases, two rays occurring once and all
other rays occurring twice. Sum those rows to obtain the
pair of private rays, called the terminals.

The squared unit inner product of **any** two rays whose
unit rows sum to a binary sum of basis rows must be one
of the following seven numbers. Each is the unique root
in (0,1) of the indicated polynomial. All seven occur on
25 rays.

| List | Polynomial in t | Extra perpendicular pairs | Colourings 00 | Colourings 11 |
|---:|:---|:---|---:|---:|
| 5 | t³ + 109t² + 4899t − 1681 | 4–13 | 11 | 6 |
| 6 | 9t³ − 139t² + 507t − 121 | 0–20, 1–20 | 15 | 4 |
| 7 | t⁴ − 108t³ + 2990t² − 20380t + 1369 | none | 13 | 6 |
| 8 | 9t² − 58t + 1 | 0–16, 1–16 | 14 | 4 |
| 9 | t³ − 67t² + 835t − 1 | 0–17, 1–17 | 14 | 4 |
| 10 | 9t³ + 29t² + 27t − 1 | 0–21, 1–21 | 14 | 4 |
| 11 | same as list 7 | none | 13 | 7 |
| 16 | 9t − 1 | 0–16, 1–16 | 14 | 4 |

Numbers of lists and rays are zero-based, from the procedure
below. The colourings satisfy every perpendicular pair and
every geometric basis. On these eight sets the terminals
are the **only** pair with a binary incidence sum of weight
two. This explains the arithmetic flexibility of the sharp
example of [057zzay](057zzay-binary-pair.md), which is list 16.

## 1. Minimal support

Choose a shortest list with a binary sum of weight two.
Write n for its number of covered rays, t for its number
of bases, r for the multiplicities and p for the number
of private rays. We have n ≥ 25 by 057zzay. A sum of
weight one is impossible by [057zzba](057zzba-single-bit.md).
Thus the terminals belong to disjoint sets of bases, and
have no common listed mate by 057zzay §1. Indeed deleting
a basis containing both leaves a singleton, and deleting
two bases witnessing a common mate leaves a shorter pair.
As there, t is even and at least six.

The same counting will apply for n ≤ 30 in a KS set by
[057zzbc](057zzbc-thirty-one-columns.md). In either setting
each terminal has multiplicity one or three. For every ray x
use d = Σ(r(y)−2) over listed mates y and m the number of
these mates private. By 057zzay §2,

    n ≥ 1+6r(x)+2d,         t ≥ 5r(x)+2d−(p−m),

where the second inequality is strict if p > m.
At a terminal d ≥ 0, elsewhere d ≥ −1. Thus the remaining
rays are twofold or fourfold. With k fourfold rays,

    n = 3t/2−1+p−k.

The list contains no nonempty sublist summing to zero
by minimality. Its rows are independent over the reals
as well. The traceless projector bound t ≤ n−5 of
[057zzav §2](057zzav-ternary-rank.md) applies using one
basis avoiding the private rays, which exists since t ≥ 6.

The [generator](pair_support.cpp) uses the marked basis
graph of 057zzay §3, placing both terminals first, then
the four-cliques for the fourfold rays and finally edges
for twofold rays. No later ray can meet two marked bases.
This would give a repeated intersection within one terminal
or a common mate of the terminals. New cliques require
distance at least four between their vertices in the
current graph. Since every subsequent ray contributes
nonnegative mate excess, the displayed bounds already
prune partial lists. A relabelling key preserves the
marked basis graph. It determines the installed rays
since each nontrivial maximal clique is one ray and the
private rays are isolated in the graph induced by the
marks. The [path, sign, order and log tests](singleton_signs.cpp)
are those of 057zzba. The orientation choice at a private
ray is available since both mates have multiplicity at
least two.

| n | Lists | Path rejection | Basis signs | Order | Logs | Open |
|---:|---:|---:|---:|---:|---:|---:|
| 25 | 1,145 | 330 | 656 | 0 | 140 | 19 |
| 26 | 4,525 | 4,507 | 10 | 0 | 8 | 0 |
| 27 | 24,774 | 21,012 | 3,474 | 0 | 287 | 1 |

The first open list has 27 rays. The other nineteen have
25 rays. We allow all additional geometric orthogonalities.

## 2. Solving twenty small polynomial systems

The [coordinate check](pair_coordinates.py) uses a positive
metric diag(1,Y,X). Choose a listed basis as coordinate
axes i,j,k. Choose p perpendicular to j, q perpendicular
to k, outside this basis. Rescaling the axes independently
makes p = (1,0,1) and q = (1,1,0). Thus X,Y are positive.
When using a sixth seed, take it perpendicular to p or q,
respectively

    (−X,C,1)    or    (−Y,1,C).

Its normalised coordinate can be set to one since otherwise
it coincides with j or k. Also C ≠ 0, since the corresponding
basis through p,j or q,k has a different listed third ray.

Obtain every further ray as the common normal of two
known neighbours. Multiply the ordinary cross by
diag(XY,X,Y) for the weighted metric. Removing a common
polynomial factor from the three components is valid since
the cross must be nonzero at every solution by distinctness.
Every other incident edge to an earlier ray yields a
polynomial that must vanish. A subset of necessary equations
suffices at this step. All edges are checked at the end.

In each equation discard repeated factors and factors of
certain nonzero sign. For the latter, all coefficients have
one sign and all powers of C have the same parity. In the
linear substitution d·v = u, one of d,u has certain nonzero
sign, so both are nonzero and factors dividing either can
be discarded. Elimination takes a gcd of nonzero pairwise
resultants in one variable. At least one polynomial of
each pair depends on that variable. Any solution must make
each resultant vanish in the remaining variables.

* Lists 0 through 4, 12 through 14 and 18 are excluded in
  one elimination. List 15 uses a single resultant in C.
  Lists 17 and 19 first substitute for C.
* In lists 6, 7, 9, 10 and 11 eliminate Y to get an
  irreducible equation in X. Over this number field the
  remaining equations have a linear gcd in Y after
  removing powers of Y.
* For 5 and 8 substitute first for X and Y respectively,
  eliminate C and recover C by the same field gcd.
* For 16 eliminate C pairwise. The further eliminations
  force 2X = 7 and 2Y²−10Y+9 = 0. Again the field gcd
  gives C.

The dictionary `charts` in the check gives each irreducible
polynomial and all three parameters. Rational isolating
intervals and interval polynomial evaluation leave one
positive-metric embedding per list, except two for list 16.

## 3. Checking geometry and extensions

The [field check](pair_fields.py) replaces a primitive root
s by θ = l·s where l is the leading coefficient of its
polynomial P of degree d. Thus θ has monic integral equation
l^(d−1) P(θ/l) = 0. Clear a scalar denominator per ray and
one for the metric. Exact arithmetic in ℤ[θ] verifies
distinctness, all listed edges and the extra pairs in the
table. No new basis occurs. The ninth power of the matrix
on bases with entry one for nonempty intersection, including
the diagonal, has different trace on all eight lists.
The terminal angles follow by taking the squarefree part
of the resultant of the monic equation with

    (u·v)² − t (u·u)(v·v) = 0

for terminals u,v. The check confirms irreducibility and
one root in (0,1) for the resulting polynomials.

For list 16 the two embeddings are isometric after the label
permutation in `conjugate`. Fix axes 0,2,3 and orient them
to have positive inner product with ray 1. For every ray x
and axes j,k compare the product of **unit** inner products
around the cycle (1,j,x,k,1), invariant under choices of ray
signs. This is a field expression since each squared norm
appears once in the denominator. The check verifies exact
equality under the permutation and θ ↦ 10−θ. Taking x = 1
and j = k first determines all three positive coordinates
of ray 1. Hence the products for each x determine the whole
rank-one projector of x in this frame.

Finally consider up to two further rays. Check pair
membership in the row span by binary reduction, using
all geometric bases to allow every sublist. A single new
basis containing both added rays with any old ray creates
no further equal pair. Any other new basis must complete
one of the extra pairs in the table.

* List 5 has one completion, with old neighbours 4,13,19.
  The only possible further basis through this completion
  labels the other new ray as the common normal with 19.
  Neither step creates any new equal pair.
* For the other lists with extra pairs each completion
  has just its two old neighbours. Completing one pair
  creates no equal pair. Completing both gives an equal
  pair on the two added rays. They have the same angle
  as 0 and 1, since both are the quarter-turn of the
  corresponding terminal in the plane normal to their
  shared old neighbour.

The old neighbour counts, pair reductions and mutual
nonorthogonality of the two completions are all checked
in the field calculation. This proves the claimed angle
classification even when the given sum is longer than
a shortest one.

## 4. Reproduction

Run in this directory with assertions enabled and SymPy
(tested with 1.14). The symmetry reduction and all seed
choices are deterministic.

```sh
set -o pipefail
g++ -std=c++20 -O3 pair_support.cpp -o /tmp/pair_support
g++ -std=c++20 -O3 singleton_signs.cpp -o /tmp/singleton_signs
/tmp/pair_support | /tmp/singleton_signs > /tmp/first-pairs.g6
python3 -B pair_coordinates.py < /tmp/first-pairs.g6
python3 -B pair_fields.py < /tmp/first-pairs.g6
```

The graph file has twenty lines with SHA-256
`d2a606ded69beab2ce83c0672e07b681f8e800d2498aa762b45da196894a1b96`.
