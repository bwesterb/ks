# Two nonorthogonal threefold stars at twelve bases

Consider a ray-critical uncolourable family of 29 or 30 distinct
real rays in dimension three with exactly twelve geometric bases.
Require every perpendicular pair and every geometric basis.

**Theorem, computer-assisted.** There cannot be exactly two
rays of multiplicity three if they are nonorthogonal.

Together with [056n](056n-two-threefold-rays.md),
[056q](056q-three-threefold-stars.md) and
[056s](056s-three-stars-and-an-ordinary-centre.md) this gives
**at most one ray of multiplicity three** at either order.

The frame for the calculation is made from the two high rays
and their common normal, whether present or absent. In particular
if this normal is absent, four exterior bases must miss the four
different octants, and every other basis is incident to one of
the high rays or to a neighbour of the first one.

## 1. Frame and degree facts

Write x,y for the two high rays and h for their common normal.
All other rays have multiplicity r equal to one or two by
[027c](../zero-arcs/027c-nine-required.md) and criticality.
Call them private and ordinary respectively. Use as axes

    1 = x,       2 = a in span(x,y) perpendicular to x,       3 = h.

Let b be the ray in span(x,y) perpendicular to y. Name the six
bases avoiding x and y the exterior bases. Each of the two
stars consists of the three bases through its high ray. The
stars have no common basis.

Use m for the number of extra neighbours, perpendicular rays
in no common basis, and z for the number of mates in at least
two bases. Use

    k(v) = Σ_mates w (r(w)−1) + Σ_extra neighbours w r(w).

We need the following restrictions.

* k(v) ≤ 7−r(v) and k(v)+k(w) ≤ 8 on extra pairs, by
  [056n §4](056n-two-threefold-rays.md).
* Private rays have m ≥ 1 and ordinary rays with z ≤ 1 have
  m ≥ 1, by the criticality argument in
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
* A high ray has m+z ≥ 2. Otherwise delete its three bases
  and colour the remaining nine with its one remaining
  neighbour zero, if needed, by
  [057c](../type-costs/057c-one-and-two-terminal-table.md).
  Erase its private mates and select it.
* A private ray with m = 1 cannot target a neighbour of either
  high ray. Omit its basis and prescribe the high ray at one
  by 027c on the eight other bases outside that star. The
  omitted basis does not contain the high ray since the extra
  pair would then be in a triangle. Thus the source can be
  selected if the omission was missed.

Write Hᵢ for the plane normal to axis i. A non-axis ray in any
Hᵢ is called a plane normal. Every ray off the three planes
is interior. A basis avoiding all axes is either an interior
triple or a side with one plane normal and two interiors, as
in [056](056-six-after-deleting-a-basis.md). Write sᵢ for the
number of sides of label i, and g for the number of interior
triples. The high ray y is a plane normal of label 3.

Each of h and b can be absent, and a can be absent. Any two
present perpendicular rays completing a three-ray frame are
in a common basis exactly when its third ray is present.

## 2. Cases without a basis at x,h or y,h

**A. The ray h is absent.** Here k(x) = k(y) = 2.
In fact if k(x) ≥ 3 then at most six bases avoid x and all
its neighbours. Among these are all three bases at y, so that
deleting y leaves at most three. By
[Rule V](../../notebook/23-sharper-rules.md) the two stars must
have a common perpendicular in the family. The same argument
applies interchanging x and y.

The exterior bases are all the bases away from the two stars.
Exactly two of them meet a neighbour of x. Since the frame is
unlisted, at least four bases must be interior triples by the
[frame lemma](../../notebook/23-sharper-rules.md). Both stars
already touch H₃, so the four other exterior bases are precisely
these interior triples.

There is no ray in H₃ besides x,y. Indeed a third ray w there
could not occur in either star, as this would require h. Each
exterior basis containing w meets a neighbour of x by the last
paragraph. If w itself is not that neighbour, the latter must
be perpendicular to both x and w and hence be h. Thus w is
perpendicular to x. Applying the same argument with the roles
of x,y interchanged gives w perpendicular to y, impossible in H₃.
In particular a,b are absent.

This gives three perpendicular pairs through x, three sides
with normal y, two sides in H₁ and the four interior triples.

**B. The ray h is present and both pairs are extra.** Here
k(h) ≥ 6, so h is private with precisely x,y as extra neighbours.
Its mates u,v are private plane normals of label 3. By the
k sum bound k(x) = k(y) = 2. Again a,b are absent. One exterior
basis is (h,u,v). One other meets a neighbour of x, since k(x)
counts that basis and the basis through h. The other four
must be interior triples by the frame lemma. The stars are
as in A, now with just one further side in H₁.

## 3. Cases with a basis at y,h

After interchanging x and y if needed, suppose F = (y,b,h)
is a basis. Apart from F, y occurs on two sides in H₃.

**C. The pair x,h is extra.** Here a is absent and k(h) ≥ 5
from the mate y and extra neighbour x. Thus k(x) ≤ 3. There
are three perpendicular pairs through x. The other contacts
of x, beyond the r(h) bases through h, all occur in sides of
label 1. Hence

    1 ≤ s₁ = k(x) − r(h) ≤ 3 − r(h).

The lower bound follows from m(x)+z(x) ≥ 2. We have g ≥ 4
since the frame is unlisted.

If r(h) = 2, its other basis is (h,u,v) with u,v private,
b is private, and h has no further extra neighbour since
k(h) ≤ 5. Thus s₁ = 1, s₂ = 0, s₃ = 2, g = 4.

If r(h) = 1, k(h) ≤ 6 allows at most one more occurrence
of a neighbour of h beyond the two sides at y and the three
bases at x. This extra occurrence, if present, is either
a side with normal b or a side with an unpaired normal in
H₃. Thus s₃ = 2+e where e is zero or one and

    s₁ + s₂ + e + g = 6,             s₁ + s₂ + e ≤ 2.

**D. Both pairs lie in bases.** The bases at h are F and
(x,a,h). They account for four units of k(h) through x,y.
Since k(h) ≤ 5, at most one of a,b can be ordinary. Choose
a private. Again s₃ = 2+e where e represents a side at b
or an unpaired normal in H₃. There are two further pairs
through x, none through a. Now

    s₁ = k(x)−1,          s₂ = k(a)−3,
    1 ≤ s₁,s₂ ≤ 3,        s₁ + s₂ + e + g = 6.

Indeed a has an extra neighbour and m(x)+z(x) ≥ 2. The upper
bounds follow from §1.

## 4. A local count on each basis

For any basis B write Z = Σ_{v in B}(r(v)−1). There are
11−Z disjoint bases. At slot v write z(v,B) for the number
of shared mates within B alone. Put

    S(v,B) = m(v) + z(v) − z(v,B),
    G(B) = 11 + Z − Σ_{v in B} k(v).

The first is the number of side rays at that slot in
[Rule B](../../notebook/23-sharper-rules.md). The second
counts untouched bases. Indeed k(v) counts touched bases at
v outside its own bases. Remove the Z−(r(v)−1) bases through
other slots of B. The remaining contacts at the three slots
are disjoint by uniqueness of the contact between disjoint
bases. Thus G ≥ 0, improved to at least four if any slot has
S = 0, at least two if any has S ≤ 1 and at least three if
two have S ≤ 1.

In case C the search uses

    k(y) ≤ 2 if m(h) = 1,         k(y) ≤ 3 if m(h) = 2.

Indeed all three bases at x are untouched at y. By
[051l](../connectivity/051l-quadrant-switches.md) these
three appearances give at least six untouched bases, so k(y) ≤ 3.
If k(y) = 3, the projection group at the pair h,b of mates of y
has weights 3,1,1,1 in cyclic order starting at x. The opposite
quadrant to x uses one further unit of k(h) outside F. Thus

    k(h) = 2 + (r(b)−1) + 3 + 1 = 5 + r(b) ≤ 7−r(h).

Here the first two terms come from F, the third from the extra
neighbour x, and the last from that further unit. Hence both
h,b are private, so the further unit is a second extra neighbour
of h. This proves the claimed limits.

## 5. Word and incidence check

Use [double_pole.py](double_pole.py). Name the cases 1 to 4
in the order A to D above. Use the octants of 056n, with signs
chosen so that the sides at y have word 03. This is possible
since y is a plane normal in H₃. Any side at its mate b then
has word 12. Changing the sign of axis 3 still lets us make at
least half the words on H₁ sides 01.

The other possible words on sides of labels 1,2 are 01 or
23, and 02 or 13 respectively. On each side name its normal
by a perpendicular pair and sign, or by an unpaired normal.
The sign determines which member of a pair is used. Enumerate
the pairs and unpaired normals within a plane in order of first
use. No member of a pair in H₁ can be used on two sides, and no
unpaired normal there or in H₂ can be used on three, since x,y
are the only high rays. Repeating an unpaired normal requires
the same word.

Use the four length-three words of 056n with repetition allowed.
In cases A–C require all four words, since the frame is unlisted.
In case D any octant common to all pure interior words must be
missed by a side of each label, by the sign test of 056n.

The remaining unknown coincidences are disjoint pairs of
interior occurrences of the same octant. Their number is fixed
by the order N and at most three, since x,y already account
for four of the 36−N repeats. Use at least fifteen distinct
interiors by [047f](../interior/047f-fourteen-interiors.md).
Within each run of identical words with the same normal,
including the case of no normal, place the bases in decreasing
order of the number of repeated interiors. In A,B choose x with
at least as many shared mates as y. Reject squares and additional
triangles among the bases and mandatory axis pairs.

## 6. Searching the remaining pairs

[double_pole.cpp](double_pole.cpp) uses the projection method of
056n. Besides the basis pairs, start with all perpendicular pairs
incident to a present axis. Every additional pair must be between
interiors or join an interior to a plane normal of the appropriate
sign. In fact non-axis plane rays in different planes cannot be
perpendicular. In a single plane with axis present a perpendicular
pair would have to be listed with that axis. In each plane whose
axis is absent there is at most one non-axis plane normal, by
the case analysis.

Use the signed logarithmic orders of
[047d](../interior/047d-orders-of-signed-log-ratios.md) and
the local projection groups of
[051l](../connectivity/051l-quadrant-switches.md). For the latter
one can adjoin a missing axis with its incident geometric bases.
This preserves uncolourability and does not change the bases
untouched at that pole. For each plane normal or perpendicular
pair thereof its group among untouched bases contains only
interiors. With u untouched bases their weights are the
occurrences there. As in 056n, unpaired groups have total
weight at most u−4, paired groups at most u and any one octant
at most u−3. At u ≥ 5 at most one octant in a group can attain
u−3.

Reserve one unit of k for each required extra neighbour still
missing by §1. Test the k and k sum limits of §1, the bounds
of §§2–4 and the degree sum bound N−12 on every basis from
047f. To test Rule B at a partial graph, use the lower counts
including the reservations. Allow each side count to rise by
any integer up to the remaining k capacity, or by zero on an
axis. Each such rise costs at least that many units of G.
Clip side counts at two, since bigger counts do not improve
the rule. The table `bound` minimises the total cost of the
rises plus the required final G. Also reserve a second extra
neighbour at a private ray whenever its first points to a
neighbour of either high ray.

Before branching, test each proposed edge on its own and then
check which others are ruled out if it is inserted. Record
these conflicts in both directions. Each independent transversal
of the initial graph gives a row requiring at least one further
perpendicular pair. Include the degree requirements as rows,
refreshing the second-neighbour requirements as edges are
added. For a row with at most three options, drop every edge
conflicting with them all. Branch on a short unmet row,
specifying its first true option. A leaf meeting all rows
would be reported as unresolved.

## 7. Check

Run `python3 -B double_pole.py` in this directory with a C++20
compiler. The driver uses 64-bit masks for the signed orders
on up to 22 interiors, and 32-bit ray masks.

| Case | Rays | Forms | Nodes | Unresolved leaves |
|---|---:|---:|---:|---:|
| A | 29 | 3,529 | 3,516,483 | 0 |
| A | 30 | 579 | 9,211,519 | 0 |
| B | 29 | 521 | 10,412 | 0 |
| B | 30 | 140 | 29,217 | 0 |
| C | 29 | 41,032 | 6,398,632 | 0 |
| C | 30 | 4,828 | 11,667,774 | 0 |
| D | 29 | 7,589 | 8,520,327 | 0 |
| D | 30 | 642 | 11,497,147 | 0 |


All 58,860 forms close in 50,851,511 nodes. The complete run,
including input generation and compilation, took about sixteen
minutes of CPU time.
