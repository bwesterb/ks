# Six bases leave a gap of thirty-one degrees

**Theorem, computer-assisted.** Given a pole p and at most six
orthonormal triples of real rays in dimension three, an independent
set can meet every triple using only rays of squared height

    h(v) = (p·v)² > d = 361/5000 = 0.0722.

Use unit representatives and impose every perpendicularity, including
those across triples. The best possible height cutoff lies between
0.0722 and 0.0724632. The example in §4 is rational.

In any uncolourable family every closed cap of radius asin √d
misses at least **seven** bases. Choose the rays of the cap. They
are mutually compatible and every perpendicular to one of them
has height at most d by Bessel's inequality. Otherwise the theorem
would finish the selection. In particular any two rays missed
together by at most six bases have separation

    angle > 2 asin √d = 31.17391…°,     |u·v| < 2139/2500.

Take the cap about their midpoint. This improves the two-ray
bound 7/8 of [027h](../zero-arcs/027h-nine-context-cuts.md)
and the general six-base height 1/20 of
[027e](../zero-arcs/027e-propagating-margins.md). It bounds
the cap radius even for ray-critical KS systems, with an example
within 0.03° of the bound at unrestricted order. The example
does not determine the sharp two-ray separation.

## 1. Moving the pole past a forced choice

Delete repeated triples and call a slot low when h ≤ d. Up to five
triples follow from [088h](088h-sharp-five-bases.md), with cutoff
D = 1−2/√5 and weak inequality h ≥ D. So consider six.

Suppose two low slots force the third ray X. The distance from p
to X is at most β = asin √(2d). Low rays are within α = asin √d
of the equator. Move the pole towards X by (β−α)/2, stopping at X
if reached earlier. At the new pole both the old low rays and all
rays perpendicular to X are within (α+β)/2 of the new equator.

Now (α+β)/2 < asin √D. Indeed

    cos(α+β) = √((1−d)(1−2d)) − d√2 > 4/√5 − 1,

as is checked by rounding the first radical down to 0.890968
and √2 up to 1.414214. Apply 088h at the moved pole to the other
five triples. The result avoids all the exclusions, so adjoining
X works. This shift applies at any count where the previous height
bound is known.

Hence each triple has at most one low slot. Remove the low slots,
leaving b pairs and 6−b triples, called contexts. For b ≤ 3 the
angular test in 027e §3 works without forcing anything. Using its
notation and table, a pair scores at least A(d), a triple at least L.
Since A(d) ≤ L it suffices to check

    3 A(d) + 3 L − 5 P − 15 C = 1978820689851/625 > 0.

The verifier repeats this check with the same exact interpolation.

## 2. Listing the remaining obstructions

For b = 4, 5, 6 retain the actual identifications of slots. Use
[027g §2](../zero-arcs/027g-five-contexts.md) on any first five
contexts. To add the sixth, choose the old vertices in it and add
fresh vertices to fill out its size. Any two old ones must have
old graph distance at least four, using edges within contexts.
Indeed the bipartite incidence graph has no cycle with fewer than
five contexts by 027g. Classify by the multiset of vertex memberships
up to permutations of the contexts. Sorting first by the list of
vertex degrees within each context only saves permutations.

The graph contains all edges within contexts, called fixed. Add an
inclusion-minimal set E of further perpendicularities preventing
every independent transversal. Every subfamily of five contexts
must still admit one by 088h since d < D. A four-cycle is impossible.
A triangle using a fixed edge can only be an original triple. For
a pair its third ray would be low. For a triple the common normal
is already its third vertex.

The [enumerator](six_patterns.cpp) takes all transversals legal
for the fixed graph. For each, record the possible contacts in E
that would kill it. Branch on a shortest unhit list, excluding
earlier options in later branches, checking the geometric exclusions
at every step. Each already selected contact must still be the
unique hit on at least one list by minimality. At each step also
check the five-context subfamilies. Both failures are permanent
under further additions.

One symmetry reduction applies when contexts are vertex-disjoint.
Fix a longest context. Each of its slots must have some contact
in E, else solve the other five and take the free slot. The target
contexts for these contacts are distinct by the triangle and
four-cycle exclusions. Up to permuting contexts of equal size
and permuting their vertices, one only chooses how many targets
are triples. After enumeration identify any two answers related
by an automorphism of the fixed contexts.

| b | incidences | minimal patterns | six-way splits | four-way splits | integer forms |
|---:|---:|---:|---:|---:|---:|
| 6 | 37 | 68 | 25 | 3 | 202 |
| 5 | 120 | 338 | 22 | 0 | 448 |
| 4 | 253 | 463 | 5 | 0 | 488 |
| total | 410 | 869 | 52 | 3 | 1138 |

## 3. Two ways to use a pencil of rays

As in 088h take unknown vectors Yᵢ = (p·vᵢ)vᵢ. Then
Yᵢ·(Yᵢ−p) = 0 and Yᵢ·Yⱼ = 0 on all fixed and added edges.
Eliminate one Y per triple using its sum p. A pair ij gives a
low vector p−Yᵢ−Yⱼ of squared norm at most d.

At a six-way split W take three neighbours of x in its perpendicular
plane. Orient each with positive product with p. Two lie on the
same side of the projected pole, counting a boundary in either
side. Name them y,z with B = h(y) ≥ L = h(z). There are three
pairs and two orders. With h = 1−h(x) and M = Yᵧ·Y_z, one has

    M ≥ L.

This follows from the identity below or by writing the angular
positions as 0 ≤ a ≤ b < π/2 and using cos a cos(b−a) ≥ cos b.
Each branch uses just M−L ≥ 0 unless it invokes S below.

In three branches a stronger test S is needed. It uses the actual
same-side and height order information of the preceding split.
Resolving y,z along the projected pole and its perpendicular gives

    h M = BL + √(BL(h−B)(h−L)),
    M−L = (B−L) √(L(h−B)) / (√(B(h−L)) + √(L(h−B))).

The second line follows by rationalising. The case h = L has
B = L and is covered by the second alternative below. At least
one of the following lists holds.

1. 5L ≤ 4B.
2. 25(h−B) ≤ h−L.
3. 20(M−L) ≥ 3(B−L) and 100(h−B) ≤ 9(h−L).
4. 100(M−L) ≥ 21(B−L).

If the first two fail then L(h−B)/(B(h−L)) exceeds (4/5)(1/25),
which exceeds (3/17)². Thus the coefficient of B−L is at least
3/20. If the second test in item 3 fails as well, use
(4/5)(9/100) > (21/79)² instead.

Each leaf L certifies positive definiteness of an integer form.
Take the weighted sum of squared norms of low vectors minus
d times the weight sum times ‖p‖². Subtract nonnegative multiples
of the branch inequalities in the form f ≥ 0, and add arbitrary
multiples of the zero inner products. Clear denominators. The
result would have to be nonpositive, yet it is positive definite
on each coordinate and p is nonzero. The [checker](six_cap.py)
verifies weights, endpoints of every split, all branches and all
pivots by integer arithmetic. The [certificate](six_cap.txt)
contains no numerical tolerance.

## 4. A rational near-match

Take six disjoint pairs 01, 23, 45, 67, 89, ab, using a = 10
and b = 11 as vertex names. Additional orthogonalities

    02 06 14 18 25 39 7a 8b

block all 64 choices. The function `example()` gives rational
representatives and a rational pole before normalisation. Complete
each pair by its normal. The maximum squared height of these six
normals is 0.072463199594… . The exact checks show that the
eighteen rays are distinct and have just the six geometric bases.
A higher cutoff forbids every normal and is impossible.

For a cap example mark, for each normal, the projection of the pole
to the corresponding pair's plane. Its squared height is one minus
the normal's. These compatible marks lie in the closed cap of
radius below 15.617° and block all normals. Any basis involving a
mark is already met. Apply [099b §1](../local-forcing/099b-sharp-angles-in-critical-systems.md)
to force the marks inside the same cap and pass to a ray-critical
subset. At most six bases are missed. At least six are missed by
088h. There is no order estimate from this construction.

## Replay

From this directory use Python 3.10+ and a C++20 compiler supporting
128-bit integers. Run with assertions enabled.

    TMPDIR="$HOME/tmp" python3 -B six_cap.py

The checker regenerates all patterns. Its inputs also include
the earlier arc table and the elementary routines of 088h.
The five-base result used in §§1–2 has its own replay in 088h.
