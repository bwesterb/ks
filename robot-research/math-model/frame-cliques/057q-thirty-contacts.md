# Nine bases with thirty contacts, and three further bases

**Theorem, computer-assisted.** The bound of
[057i](057i-nine-disjoint-bases.md) is sharp. Nine disjoint
orthonormal bases of real rays in dimension three can have **30
contacts** without any orthogonal triple assembled across three
bases. Here is such an example. In row i column j the digit is the
slot of base i meeting base j perpendicularly. A dot means there is
no contact. Number bases and slots from zero.

    -0001.1.1
    0-1100.22
    01-201100
    012-1001.
    0122-01..
    .0122-010
    0.1110-01
    .001.10-1
    001..122-

This pattern has three further properties.

1. Its realisation is unique up to orthogonal maps. One parameter
   solves an irreducible quintic.
2. Any further base disjoint from these nine has at most **four**
   contacts to them. Four is possible.
3. Add **any three further required bases**, allowing shared rays.
   The system is colourable, imposing all perpendicular pairs and
   the twelve required bases. In particular this pattern cannot
   occur in an uncolourable family with at most twelve required
   bases.

The last argument uses the colourings of the original 27 rays.
The perpendiculars to each new ray specify a set of those
colourings compatible with choosing it. Very few distinct sets
are possible. A test of these sets for the three new bases leaves
only 42 exceptional triples of distinct bases. Each of the bases
in these exceptions has fixed geometry, allowing an exact check.

## 1. Rigidity

Denote slot j in base i by 3i+j. Work in orthogonal axes with
diagonal metric

    G = diag(xt(1+x), x, 1),     x,t > 0.

For bases 2 and 3 use the following representatives.

| Ray | Coordinates |
|---:|:---|
| 6 | (0,1,0) |
| 7 | (0,0,1) |
| 8 | (1,0,0) |
| 9 | (1,1,−x) |
| 10 | (−1,t,−xt) |
| 11 | (0,1,1) |

Indeed 8 and 11 make the unique contact. Rescale axes 2 and 3
to put 11 in the indicated form. Normalise the third metric entry
and name the second x. Rescale ray 9 and the first axis to make
both the first two coordinates of 9 one. Write the first metric
entry as xt(1+x). This gives the table by orthogonality.

Put a = 1+x, b = 1+x+t, d = a+tb. Each ray in the next table is
the common perpendicular to the indicated two earlier rays. All
the formulas can be checked by the two dot products in G.

| Ray | Earlier rays | Coordinates |
|---:|:---|:---|
| 0 | 9,6 | (1,0,ta) |
| 4 | 7,10 | (−1,−a,0) |
| 14 | 6,10 | (−1,0,a) |
| 19 | 7,9 | (−1,ta,0) |
| 3 | 4,0 | (−1,t,x) |
| 5 | 4,3 | (−1,t,−tb) |
| 13 | 3,14 | (1,1,xt) |
| 21 | 6,5 | (−b,0,xa) |
| 22 | 21,10 | (−1,−d,−tb) |
| 12 | 13,14 | (1,−t(xt+a),xt) |
| 16 | 7,22 | (d,−ta,0) |
| 17 | 16,9 | (1,d,d+ta) |
| 18 | 19,21 | (1,1,tb) |
| 1 | 12,18 | (−xtb−x−t,−ta,xa(xt+1)) |

The remaining rays 2,15,20,23,26,24,25 are determined in that order
by the pairs (0,1), (3,16), (18,19), (21,22), (22,19), (26,5),
(26,24).

Now 1 is perpendicular to 0, and 17 to 12. Their respective dot
products are

    xta (1−t−xt²),         xt(1+t) (1−x(1+t)(x+t)).

Thus 0 < t < 1 and x = (1−t)/t². Substitution gives

    f(t) = t⁵+t⁴−2t³+t²+t−1 = 0.

The derivative is 1+5t⁴+2t(1−t)(1−2t), at least 1/2 on [0,1].
The endpoint values of f have opposite signs so there is exactly
one possible t. This proves uniqueness as a configuration of rays,
since the choice of axes only prescribes a Euclidean metric on the
given coordinates.

## 2. Existence and arithmetic

The polynomial f is irreducible modulo two. It has no root there
and has remainder one modulo t²+t+1, the sole irreducible
quadratic. These tests suffice in degree five. Thus it is
irreducible over the rationals. A polynomial calculation at the
chosen real root vanishes exactly when its remainder modulo f is
zero.

[quintic.py](quintic.py) multiplies the metric by t³ and the first
two displayed vectors of base 3 by t², clearing denominators. It
constructs each subsequent vector as the cross product of G times
its two predecessors. It checks all pairs for distinctness and the
exact perpendicularity graph, then checks the graph has only the
nine indicated triangles. This proves existence. If standard
coordinates are preferred multiply the three vector components
by the square roots of the three metric entries respectively.

## 3. All possible further bases

For a ray u let N(u) be the set of old rays perpendicular to it.
Call u strong if |N(u)| ≥ 2 and weak otherwise. A strong ray is
determined by two members of N(u). Taking every pair of old rays
gives 173 distinct strong rays, including all 27 old ones. Outside
the old rays, only three have more than two such neighbours. Their
sets N are

    {2,5,11},       {4,17,26},       {5,14,16}.

Consider a further base.

* Two strong members determine the base. Choosing all orthogonal
  pairs of strong rays gives 305 distinct bases.
* Suppose only u is strong, u is outside the old rays and both
  weak members have a neighbour. Write v,w for their respective
  old neighbours. They are distinct since otherwise u would be
  that common neighbour. Neither is perpendicular to u since that
  would make one weak member an old ray. The weak members are
  determined as the common perpendicular of u,v and of u,w
  respectively. They are orthogonal exactly when the projections
  of v,w to u⊥ are orthogonal, that is

      (u·u)(v·w) = (u·v)(u·w).

  Test this equation and the two singleton neighbourhoods. It
  gives nine further bases.

Call these 314 bases fixed. In the first case the two strong sets
N determine the base, and in the second the three sets do so.
Among the fixed bases disjoint from all the old ones, 33 have
neighbour counts (0,2,2) and nine have (1,1,2). All 42 therefore
give four contacts. In every remaining disjoint base either all
three rays are weak or one is strong and another has no neighbour.
This proves the four-contact bound.

## 4. Colouring with three more bases

For each of the 201 possible neighbourhoods N, including the
empty set and all singletons, let P(N) be the set of old colourings
which give zero to all of N. There are 307 old colourings by
direct enumeration of the choices on the nine bases. For each new
base record the ordered triple of the three sets P, in any order.
Keep the fixed bases individually. For the other bases it suffices
to consider the following profiles, described by their sets N.

* Three distinct singletons. When all rays are weak, no nonempty
  neighbourhood repeats, since a repeated neighbour would be
  the third member, a strong ray. We may enlarge empty
  neighbourhoods to fresh singletons.
* One old ray u and two weak members. Both weak neighbourhoods
  are {u}.
* One strong ray u outside the old rays, one empty set and one
  singleton outside N(u). As in §3 a common neighbour of u and
  the other member would give an old third member. If both weak
  neighbourhoods are empty, enlarge one to a singleton outside
  N(u).

Enlarging a neighbourhood only shrinks its set P. There are 6599
profiles on this list. Delete a profile if another still in the
list has, after some permutation, each of its three P sets contained
in the corresponding one. This leaves 3575 profiles. Every deleted
profile has a remaining one below it by transitivity.

For three new bases, consider the 27 ways of choosing one slot
from each. Keep those with a common old colouring in all three
sets P. Every pair of **disjoint** bases has at most one contact.
Hence we can lose at most the three choices through one specified
pair of slots for each pair of bases. Try all such deletions.
Allowing even an absent contact to make a deletion is harmless.

**Why pairs of sharing bases need no deletions.** Suppose a
remaining choice x,y,z from the respective bases A,B,C is free of
conflicts between disjoint bases. We can meet all three with an
independent subset of these rays. Indeed if x,y are perpendicular,
A and B share a ray. One of x,y must be the shared ray, since
otherwise the two bases have the same two perpendicular directions
in its orthogonal plane. Say x is shared. If x,z are compatible
we are done. Otherwise A,C share x or z. In the first case x
alone suffices. In the second, z meets A,C. We may select z and
y since y perpendicular to z would make x,y,z an orthogonal
triple, forcing A and B to coincide. This proves the claim for
three distinct bases. Fewer bases can be handled by appending
arbitrary further distinct ones.

A choice surviving the deletions gives the required colouring,
by adjoining that independent subset to a common old selection.
This still works if any of the three profiles was replaced by one
with smaller P sets, since we tried all possible locations of
the deleted pairs after relabelling slots.

## 5. Finite check

Run `python3 -B quintic.py` with assertions enabled and a C++17
compiler. The Python script checks the geometry and computes the
profiles. It compiles [three_more.cpp](three_more.cpp) and passes
the lists to it. The C++ check takes all unordered triples with
repetition among the 314 fixed and 3575 remaining profiles. For
each first two profiles it tabulates the number of choices of two
slots compatible with each possible third slot. A third profile
giving more than nine choices in total needs no deletion test.

Only 114 triples can have all their choices deleted. Each consists
entirely of fixed bases. They comprise 39 triples with one distinct
base, 33 with two and 42 with three. For every one the Python
checker finds three slots with a common old colouring and pairwise
nonzero dot products in the actual geometry. Repeated choices of
the same ray present no problem. This finishes the extension proof.
