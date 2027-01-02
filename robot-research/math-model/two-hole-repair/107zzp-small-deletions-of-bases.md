# Small sets of bases losing more rays than bases

Let k distinct real orthogonal triples cover n distinct rays in
dimension three. Take any list, even if it omits geometric bases.
A ray is private if its multiplicity r is one, ordinary if r = 2.
Write

    h = Σ max(0,r−2),          P = 2n−3k+h.

Thus P is the number of private rays. We count a ray as lost
when every listed basis through it has been deleted.

**Theorem, by hand.** Suppose deleting any s ≤ L bases loses
at most s rays, for some positive integer L. Set

    b(2j+1) = 2^(j+1) − 1,
    b(2j+2) = 2^(j+3)/3 − 1.

Then

    b(L)(2n−3k) + h ≤ k,                                          (1)

with h replaced by 2h/3 at L = 2. In particular

| L | Necessary |
|---:|:---|
| 1 | 2n+h ≤ 4k |
| 2 | 5n+h ≤ 9k |
| 3 | 6n+h ≤ 10k |
| 4 | 26n+3h ≤ 42k |
| 5 | 14n+h ≤ 22k |

The first three lines are sharp even with all geometric bases.
At L = 4 the inequality is strict for a nonempty list of all
geometric bases on at most thirty real rays.

A violation produces bases that can be deleted in order,
losing **at least one ray at each step** and at least one
further ray in total.

## 1. Application to enumeration

**Every nineteen bases on at most thirty rays have fourteen
among them on at most twenty-four rays.** With n = 30 use
L = 5, since 7·3 > 19. After deleting the indicated s ≤ 5
bases, at most j+10 rays remain on j = 19−s bases. The same
bound already holds if n ≤ 29. Maintain it down to j = 14.
Indeed at n = j+10 we have 3j < 2n, so remove a basis with
a private ray. Below equality remove any basis.

The resulting order can have at most j+10 rays at every
prefix of j ≤ 14 bases and at most j+11 through j = 19.
Within the initial block of s removals use the order above.

In a ray-critical uncolourable family through thirty rays,
imposing all geometric constraints, the fourteen-basis
prefix necessarily occurs among the **463,821** signed
graphs of [107zzn](107zzn-one-exception-at-sixteen.md).
Indeed [047f](../interior/047f-fourteen-interiors.md) bounds
the sum of degrees on each basis by eighteen, so its
multiplicity sum is at most nine. Multiplicity six would
force the twelve mates to have degree three each, hence
all private. Higher multiplicity is impossible. The other
thirteen or more bases would need at least 39 pairs on at
most seventeen rays, impossible by
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
These are the initial bounds used to generate those prefixes.

Here are further guaranteed prefix sizes j with at most j+10
rays. They apply to arbitrary lists.

| Starting ray limit | k = 15 | 16 | 17 | 18 | 19 |
|---:|---:|---:|---:|---:|---:|
| 30 | 9 | 9 | 10 | 11 | 14 |
| 29 | 9 | 10 | 11 | 13 | 19 |
| 27 | 10 | 13 | 17 | 18 | 19 |

For each entry start with w = n−k at the indicated limit.
While w > 10 take the first L with b(L)(2w−k) > k. Replace
k by k−L and w by w−1. To justify this update, if equality
holds in the current ray limit use the theorem with that L.
As soon as the difference between rays and bases falls to
w−1 or below, maintain that bound for the remaining steps.
At difference w−1 a private ray exists since k < 2(w−1).
This also proves the update if the initial bound was strict.

## 2. Rooted trees in the ordinary graph

Form the simple graph on the k bases with one edge for
each ordinary ray. A pair of bases cannot share two rays.
Under the hypothesis each private ray belongs to a different
basis. Use these P bases as roots.

Set j = floor((L−1)/2). The ordinary balls to distance j
from the roots are disjoint trees. An overlap gives a simple
path between two roots on at most 2j+1 vertices. Its ordinary
edges and the two private rays give too many losses.
An extra edge within one ball, together with the two tree
paths back to the root, yields a connected graph with a
cycle on at most 2j+1 vertices. Count its ordinary edges
and one private ray. For even L no two balls are adjacent
either, by using a path on at most 2j+2 vertices. In all
these cases start at a root and work outwards along a
spanning tree to lose at least one ray per deletion.

For odd L charge one per vertex of these trees. For even
L also charge 1/3 per ordinary edge going from a tree to
the outside. The total is at most k since an outside vertex
has at most three such edges. With every available slot
ordinary, the charge per tree would be b(L). Its root has
two slots after the private ray, every nonroot vertex has
two after the parent edge.

A slot occupied instead by a ray of multiplicity at least
three reduces the charge by c(d) at depth d, where

    c(j) = 0 for odd L and 1/3 for even L,
    c(d) = 1+2c(d+1)     for d < j.

This counts precisely the missing child and its descendants,
including the outside edges in the even case. Use zero outside
the trees. In particular b(L) = 1+2c(0).

## 3. Paying for high multiplicities

For r ≥ 4, the reduction from the r slots of a ray is at most

    r c(0) ≤ (r−2)(b(L)−1).

The same bound holds at r = 3 when L ≥ 3. If at most one
slot is at a root, use c(0)+2c(1) ≤ 2c(0). If two are at
roots, the third cannot have positive cost. Otherwise delete
the two roots and the entire tree path from the third slot
to its root. With d the depth of the third slot this uses
at most 3+d bases. For odd L positive cost gives d ≤ j−1.
For even L we have d ≤ j. Both give 3+d ≤ L. Every component
of this union of root paths has its own private ray. Those
rays and the tree edges already pay for all vertices, and
the threefold ray gives one more. Again take roots first,
then parents before their children.

Thus the total charge is at least

    b(L) P − (b(L)−1) h = b(L)(2n−3k)+h.

At L = 1 there is no reduction. At L = 2 we have c(0) = 1/3,
so use r/3 ≤ r−2 on every high ray. The total is then at
least (5/3)P−h, as required.

## 4. Equality for four deletions

At L = 4 every vertex in the trees has positive slot cost.
At equality every vertex outside them has all three slots
on ordinary edges to the trees. Thus no high ray has an
occurrence outside. The argument in §3 gives strict savings
for a threefold ray with at most one occurrence at a root,
and two there were impossible with the third at positive cost.
A fourfold ray could reach equality only with all four
occurrences at roots. Deleting these four loses their four
private rays and that ray, a contradiction. Larger r already
gives strict savings. Hence h = 0.

The ordinary graph is bipartite, placing the roots and outside
vertices on one side and all first neighbours on the other.
Equality requires k = 13P/3 and n = 7P. For 0 < n ≤ 30 this
forces P = 3. Subtract the frame sums on the two sides as in
[041b](../matching/041b-one-exceptional-ray.md). The ordinary
ray projectors cancel. The three private projectors sum to
a multiple of the identity, hence to the identity by trace.
Thus the three private rays form a geometric basis. They
are in different listed bases. This is impossible if all
geometric bases were used.

## 5. Sharpness

Here are examples with h = 0. No extra pairs occur outside
the specified bases in any of them.

**One and three deletions.** Take five unit vectors zᵢ of
squared height s = 1/√5 and positive last coordinate, with
longitudes 144i degrees for i modulo five. Consecutive vectors
are perpendicular. Complete zᵢ₋₁,zᵢ by xᵢ with positive height.
This gives five bases on ten rays, attaining equality for L = 1.

Take a second copy, denoted by primes, rotated in longitude
through δ, where

    t = 1−2s,       cos δ = −t/(1−t) = 1−√5/2,       90° < δ < 108°.

Both xᵢ and xᵢ′ have squared height t, so xᵢ ⟂ xᵢ′.
Complete these pairs by five rays pᵢ. The fifteen bases now
cover 25 rays, attaining equality for L = 3. The ordinary
graph consists of two five-cycles with corresponding vertices
joined by paths of length two through the five private bases.
A set of at most three vertices induces a forest with at most
one private basis per component. Its edges and private rays
therefore count at most the number of vertices.

For the geometric check xᵢ has longitude 144i+108 degrees.
This is opposite the bisector of the projections of zᵢ₋₁,zᵢ.
For two z-type rays orthogonality requires longitude difference
±144°, for z and x it requires ±108°, and for two x-type rays
it requires ±δ. These give exactly the specified pairs since
δ is no multiple of 36°. Each pᵢ has squared height 1−2t,
too large to be perpendicular to any z or another p by
Bessel's inequality. Its plane contains at most two rays of
squared height t, and these are already xᵢ,xᵢ′. This also
proves distinctness.

**Two deletions.** Use four full bases, one the coordinate
axes e₁,e₂,e₃ and three given by the rows below.

| i | uᵢ | vᵢ | wᵢ |
|---:|---|---|---|
| 1 | (0,1,−4) | (4,4,1) | (17,−16,−4) |
| 2 | (−1,0,1) | (5,8,5) | (4,−5,4) |
| 3 | (1,2,0) | (4,−2,25) | (10,−5,−2) |

Add six bases by completing eᵢ,uᵢ and vᵢ,wᵢ₊₁ cyclically.
Direct dot products give 18 distinct rays and precisely these
thirty pairs including basis edges. The ordinary graph is the
complete graph on four vertices with each edge subdivided once.
No two of the six private bases share a ray. Hence no deletion
of at most two bases loses more rays than bases, with 5n = 9k.
