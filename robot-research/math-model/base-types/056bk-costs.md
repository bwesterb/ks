# Costs of forced assignments at nine and ten bases

Take real rays in dimension three with all geometric bases and
perpendicularities imposed. We use only
[056bi](056bi-two-zero-cost.md),
[056bj](056bj-nine-base-cost.md) and earlier bounds.

**Results.**

* Nine bases forcing two external perpendicular rays to zero
  need at least **22 covered rays** if the common perpendicular
  of the two forced rays is also external.
* Ten bases forcing a ray to one require at least **24 rays**.
* At twelve bases on 29 rays in a ray-critical KS family,
  mutual cubic links form a matching. Two loose bases cannot
  both belong to the same predecessor set of 056bh.

## 1. Two perpendicular forced zeros

Take a set R covered by its nine geometric bases, and a frame
(a,u,w) disjoint from R. Suppose neither u nor w can be
selected while meeting the nine bases. We require only those
bases, allowing all contacts to u,w. By 056bi §4 it suffices
to exclude |R| = 21.

Adjoin a,u,w and require their basis. This forces a to one on
24 rays. By [037](../prescribed/037-horizontal-choice.md) each
of u,w has degree at most five there. Let D(u) be the neighbours
of u in R, and similarly for w. Each set has size at most three,
and every colouring of R must select a member of each set. Each
needs at least two rays by
[037b](../prescribed/037b-forced-one.md).

In axes u,w,a any ray of D(u) has nonzero a coordinate, since
it differs from w. Likewise for D(w). Inner products across
the sets are products of the nonzero a coordinates. Moreover
two different rays within either set have an external common
perpendicular. Thus a basis cannot meet both sets or meet
one set twice. One of the two sets has total multiplicity
at most four. If it has size two this contradicts 056bj.
If it has size three this contradicts 056bi §3.

## 2. The mates of a forced one

Suppose now that ten geometric bases force u to one. By
[037b](../prescribed/037b-forced-one.md) it suffices to
exclude 23. Every ray belongs to a base. Otherwise, if the
unused ray is u, simply switch it off in any colouring, which
exists by [036](../frame-average/036-ten-bases-always-colour.md).
For any other unused ray delete it, give u zero by 037b and
restore that ray at zero.

Let r be the multiplicity of u. Every neighbour of u is
forced zero, so it belongs to exactly one base by
[027c](../zero-arcs/027c-nine-required.md). In particular
the r bases through u share no ray with any of the other
10−r bases. By [056bi §4](056bi-two-zero-cost.md), r ≥ 2.

Let R comprise the 22−2r other rays outside the r bases at u.
For each of the 2r mates v in those bases let D(v) be its
neighbours in R. These sets are disjoint by uniqueness of the
common perpendicular. Each has one or two rays. An empty set
would allow deletion of v, giving u zero by 037b, and restoration
by the complementary bit to its opposite mate. The upper bound
follows from [037](../prescribed/037-horizontal-choice.md).
In particular r ≤ 5.

## 3. Count the occurrences

The nine bases left by deleting the basis of v cover 21 rays.
They forbid zero on all of {u} ∪ D(v), since otherwise v
could be selected. These terminals lie in v⊥.

If |D(v)| = 1 these two terminals would contradict 056bj.
Thus every mate has |D(v)| = 2. Since the sets are
disjoint, 4r ≤ 22−2r gives r ≤ 3.

For each mate the sum of the three terminal multiplicities
is at least five by 056bi §3. The multiplicity of u is r−1
in these nine bases. Writing r(z) for multiplicity, we obtain

    Σ over z in D(v) of (r(z)−1) ≥ 4−r.

Summing over the disjoint sets costs at most the repetition
excess 3(10−r)−(22−2r) = 8−r of R. Hence 2r(4−r) ≤ 8−r.
For r = 2 the left side is eight and the right side six.
For r = 3 the left side is six and the right side five.
Both are impossible.

## 4. Consequences for cubic arrows

Use [056bh](056bh-cubic-arrows.md) and 056bi §4. In a
ray-critical KS family having T geometric bases, any mutual
tree on d = T−9 bases forces zero on the two nonendpoint
slots at a leaf. The entire leaf basis is disjoint from the
remaining nine bases. Thus the bound in 056bi improves to

    n ≥ 28 for d = 2,        n ≥ 24 + 2d for d ≥ 3.

Indeed each link uses two distinct private endpoints and at
least four additional rays occur in such a tree, as in 056bi.
For T = 12 and n = 29 this says **no basis participates in
two mutual pairs**. At n = 30 a three-basis mutual tree can
occur only if the two leaves share a ray. For T ≥ 13 and
n ≤ 31 no mutual tree can attain T−9.

At T = 12 on 29 rays a predecessor set of two bases cannot
consist of two loose bases, meaning bases with only private
rays. Deletion would leave only 23 rays forcing a one in ten
bases. The ten are all the geometric bases on the remaining
rays, since each deleted basis lost a private source.

## 5. A variant using only k ≤ 4 of 056bj

Here is a way to verify all results of this note with fewer
cases from the two-normal calculation. For §1 one needs
only k ≤ 4. In §3 a singleton D(v) now requires total
multiplicity at least four on its two terminals, by the
k = 2,3 cases. This gives the same estimate r(z)−1 ≥ 4−r
for its sole z. To bound r by three, suppose that r ≥ 3.
We show that at most one mate can have a singleton set.

For any mate v discard its unique base and try v at one.
This is impossible on the other nine. Among these are the
r−1 pairs of other mates of u, each with u excluded. A mate
a in such a pair has at most |D(a)| active blockers. Each
remaining perpendicularity other than its mate and u must
be to a ray of R. Use the directed contact convention of
[056ae](056ae-blockers-on-both-sides.md).

Assume at least two mates have singleton sets. There are at
least r−1 possible poles v with the following properties. The
other bases through u still contain two such mates, and one
of the following holds.

* Two different pair contexts have an endpoint with at most
  one active blocker.
* One pair context has its two endpoints missing blockers
  on opposite sides of its plane.

Indeed if two singletons lie in different bases, either mate
of any third basis works, giving 2(r−2) ≥ r−1 choices.

Suppose two mates a,b from the same basis have singletons
s,t respectively. Take both choices v,w in another basis through
u as possible poles. Orient s,t towards u. They are nonorthogonal
to u since the common perpendicular of u,a is b and conversely.
Their projections in u⊥ are nonzero and perpendicular, along
b,a respectively. The projections of s,t on each of v,w are
nonzero since the two bases have different pairs of axes.
Consequently

    (v·s)(v·t) + (w·s)(w·t) = 0

using unit v,w. For the pole with negative product, orienting
s,t towards it makes them lie on opposite sides of the plane
of a,b. Thus the endpoints of that pair lack blockers on
opposite sides. This gives a choice in each of r−1 bases.

For any of the eligible poles v, let k be the number of pair
contexts after its selection. Write r(z) for multiplicity.
Then

    k = (r−1) + Σ over z in D(v) of r(z),

since the excluded slots in the nine bases are u and these z.
At least one eligible v has k ≤ 6. Otherwise each contributes
at least 6−r repetitions in D(v). The disjoint D(v) then
require at least (r−1)(6−r) repetitions. This exceeds the
entire repetition excess 3(10−r)−(22−2r) = 8−r of R for each
of r = 3,4,5.

Use that pole. The number m of contacts in the nine active
contexts satisfies

    m ≤ 4(r−1)−2 + (10−r)(9−r)/2 − (8−r).

Indeed the 2(r−1) mates contribute at most two contacts apiece,
and at least two of them have only one. Contacts within R
require disjoint pairs of its bases, with at most one contact
per such pair. The number of intersecting pairs there is at
least the repetition excess. At r = 3,4,5 the right hand side
is 22,21,21 respectively. But 056ae §1 gives at least 23
contacts in either of the two cases above when k ≤ 6. This
contradiction proves the claim.

The disjoint sets now require at least 4r−1 rays in R. Hence
4r−1 ≤ 22−2r gives r ≤ 3.
