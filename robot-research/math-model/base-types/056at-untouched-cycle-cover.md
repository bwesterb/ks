# Closing the side choices before counting turns

Let X be a ray that cannot receive zero in a finite real family
in dimension three. Impose all perpendicular pairs and all
geometric bases. Call the neighbours of X horizontal and the
other rays except X active. A basis of three active rays is
**untouched**. A basis with one horizontal and two active rays
is a **side**. Let t count untouched bases.

The [winding test](../connectivity/051n-winding-number.md)
of 051n uses four slots for every group of projections.
Here is a version that keeps the individual rays even when
their projected directions agree. Except where both members of
a horizontal pair occur on sides, **the only required visits are
those to the occurrences in the t untouched bases**.

**Example consequence.** Suppose t = 6 and every perpendicular
pair of horizontals has at most one member occurring on sides.
Take an active ray v in two untouched bases which has no paired
horizontal neighbour. Then there is a directed cycle cover as
in §3 with exactly eighteen visits, two at v. After contraction
of the projection groups there are exactly two simple cycles
using all steps between different groups. Both visit the group
of v. In particular every contact between groups on the cover
has directed azimuthal turn strictly between 90° and 180°.

At twelve bases this applies to a threefold X with three
sides, at most one repeated mate per basis through X, and a
repeated ray v as above. Section 4 gives a
test using only the quadrants at the frame of a basis through X.

## 1. A graph on the untouched rays

Use unit vectors, orienting active rays towards X. Project them
to the plane perpendicular to X. The two active choices on any
side have opposite projected directions. Any active ray has
at most one horizontal neighbour, its common perpendicular
with X.

Take a vertex for each distinct ray v occurring in an untouched
basis, with weight equal to its number of such occurrences.
Give v the set A(v) consisting of

* v itself,
* if v has a horizontal neighbour h, the active choice with
  the **same directed projection** as v on every side through h.

All directions used here are well defined. The neighbours of h
project along one line, and the two choices on each side give
the two orientations. The rays in A(v) are independent since
their vertical coordinates are positive and their projections
are positive multiples of one another. Say that v uses h in
the second case, including when h has no sides.

For each perpendicular pair h,k of horizontals with sides at
**both**, add four auxiliary vertices of weight one. Take the
two directed projections for h and the two for k. A vertex at h
uses h, and A there consists just of the aligned choices on all
sides at h. Similarly at k. Write a for the number of these
four-vertex sets.

Join two vertices v,w whenever

1. A(v), A(w) contain a perpendicular pair across them, or
2. they use perpendicular horizontals h,k.

In rule 1 the directed azimuthal turn is strictly between 90°
and 270° by positivity of the vertical coordinates. In rule 2
it is 90° or 270°. The four auxiliary vertices for h,k form
a clique. The opposite ones using the same horizontal have
perpendicular choices in a side there.

**Claim.** An independent set has weight at most t+a−1.

Indeed at most one vertex of each untouched basis and of each
auxiliary clique can be selected. Suppose every such requirement
is met. Give one to the union of the selected A sets. This is
independent and meets all untouched bases. Give zero to each
horizontal used by a selected vertex, since its sides are met.
A horizontal with no such use has no selected active neighbour,
by uniqueness of the horizontal neighbour.

In a horizontal pair with one member used, give the other
one. Both cannot be used by rule 2. In a pair with neither
used, at most one member has sides by the auxiliary clique
requirement. Give that member one, breaking ties arbitrarily
when there are no sides, and the other zero. Give one also
to each unused unpaired horizontal. This completes the colouring
with X zero, proving the claim.

## 2. A cover with a budget

Use [051n §1](../connectivity/051n-winding-number.md), the
weighted cycle covering theorem with the vertices ordered
around the azimuth circle. Each vertex has a neighbour in an
untouched basis or auxiliary clique. There is a multiset of
directed cycles on this graph, with both orientations of every
edge available. Each vertex is visited at least its weight
and the sum of windings is at most t+a−1. For a step of
positive turn θ write its price as (θ−90°)/90°. Every price
is nonnegative.

The total weight of vertices is 3t+4a. Writing e for the
number of visits in excess of this total gives

    e + Σ prices ≤ t−4.                                           (1)

This follows by subtracting 3t+4a from four times the bound
on winding.

Use the groups of [051l](../connectivity/051l-quadrant-switches.md).
A horizontal pair gives one group of all vertices using either
member. Each unpaired horizontal similarly gives one group.
Every vertex using no horizontal is a group by itself. Ignore
empty groups. Within a group all angles agree modulo 90°.

The cover gives a circulation between groups. Each step between
different groups comes from rule 1, so has strictly positive
price. On each directed simple cycle after contraction these
prices sum to a positive **integer** since the angles telescope
modulo 90°. Hence the circulation is a sum of at most t−4
directed simple cycles. When using this count ignore all steps
within groups, which have nonnegative integer prices.

The cover also induces one on the slots of 051n. Map each
vertex to its direction slot, and for every group without an
auxiliary clique insert one full circuit of forward quarter
turns. Include groups of 051n with no vertices here. This supplies
one extra visit to each such group's four slots.
Any rule 1 edge crossing groups maps to an actual contact
between the slots since the additional side choices are in
those very slots. Thus (1) keeps the accounting in 051n.
It additionally specifies which individual vertices supply
the contacts and restricts intermediate visits in groups
without an auxiliary clique.

## 3. Two cycles at six untouched bases

Suppose t = 6 and v occurs in two untouched bases without
using any paired horizontal. Its group contains just v.
Indeed if v uses an unpaired horizontal, that group has at
most t−4 = 2 occurrences in untouched bases by 051l, and
has no auxiliary vertices.

The two visits at v require at least two directed cycles
after contraction of the groups. Inequality (1) therefore
forces all of the following.

* There are exactly two simple cycles on the groups, each of
  price one. Each group consisting of a repeated vertex alone
  occurs on both. There are no excess visits to any vertex.
* Within a group only forward quarter turns can be used, hence
  only rule 2 edges. In particular every visit to a vertex
  using an unpaired horizontal has to enter **and** leave on
  contacts with other groups. The same applies to a vertex
  using no horizontal.
* Each step between different groups has price strictly
  between zero and one. Each simple cycle has at least two
  steps, all of positive price. Thus every such step has turn
  strictly between 90° and 180°. Each cycle follows its groups
  in cyclic order modulo 90°, making one revolution in that
  order.

In particular the number of visits is exactly 18+4a. The two
cycles here concern the steps **between** groups. One need
not be able to concatenate them at the original vertices in
the order given by the decomposition.

For example, if all vertices use no horizontal then a = 0 and
each group is a single vertex. Each cycle has length congruent
to three modulo four, since the total turn on a cycle of
length p and price one is (p+1)90°. The only possible length
pairs are (3,15) and (7,11).

## 4. A matching test on the quadrants

Keep the hypotheses of §3. Choose four consecutive quadrants
with boundaries missing every projection. Write nᵢ for the sum
of the weights in quadrant i modulo four. Replace each vertex
by as many copies as its weight. Make left and right copies
of this new list.

**A perfect matching from left to right is necessary** with
the following restrictions.

* Each step uses an edge of §1. It goes from quadrant i to
  i+1 or i+2. Within a group it goes to i+1.
* Exactly **5+a−nᵢ₊₁** steps leaving i go to i+2. There are
  just two such steps over all i.
* In the decomposition on groups in §3 each simple cycle uses
  precisely one step of advance two.

Indeed there are no extra visits, so use the directed steps
of the cover. On a step of advance d the price is d−1 plus
the difference of the two residues within their quadrants
in quarter-turn units. These residues are equal throughout
each group. They cancel around each simple cycle on groups,
giving the last assertion. If eᵢ steps from i have advance two,

    nᵢ₊₁ = nᵢ − eᵢ + eᵢ₋₁.

Hence nᵢ+eᵢ₋₁ is constant and its four values sum to 20+4a.
This proves the formula. Thus after subtracting a from each,
the quadrant counts are permutations of (5,5,5,3) or (5,5,4,4).

The first two tests alone can be made by bipartite matching,
trying the two exceptional steps explicitly. For a coordinate
frame (X,Y,Z) take the boundaries along the projections of
Y and Z with an infinitesimal common rotation to handle ties.
The quadrants then use only coordinate signs and the chosen
direction of this rotation. In a partially specified graph one
can retain every possible edge in this matching test. This is
safe when the groups, directions and side assignments are fixed.

At twelve geometric bases with X threefold and three sides,
six bases are untouched. If every basis through X has at most
one other ray of multiplicity above one, then a = 0. Thus the
test uses just eighteen left and eighteen right copies whenever
the repeated ray hypothesis holds. At orders 29 and 30 one
can use [056v](056v-two-nonorthogonal-high-stars.md) in the
ray-critical setting to restrict all rays other than X to
multiplicities one and two.

## 5. Two strict improvements

For examples take the [Conway–Kochen list](../../experiments/local-minimality/ck31.txt)
and [Peres list](../../experiments/local-minimality/peres33.txt).
Index rays from zero after the first line. In either list
delete ray 1. Use X at original index 30 in the first case
and original index 3 in the second.

Both have t = 10. Minimise total winding and subtract the
number of four-vertex sets, using all projection groups in
051n and just the auxiliary cliques in §1 here. The adjusted
minimum is **9 in 051n and 10 here** for each case. Thus (1)
certifies a colouring with X zero in each reduced list.

Run `python3 -B untouched_turns.py` in this folder. The
[checker](untouched_turns.py) uses the exact quadrant signs
and assignment routine of 051m.
A step costs one precisely when it crosses the cut before
quadrant zero, which can be read from its endpoint quadrants
since each turn is at least 90° and at most 270°.
