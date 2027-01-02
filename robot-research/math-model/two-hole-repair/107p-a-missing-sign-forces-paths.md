# A missing sign forces alternating paths

Let X be a ray-critical uncolourable family of N distinct real
rays in dimension three with all T geometric bases and all
perpendicularities. Let S be an independent set of s ≥ 7 rays
meeting every basis except F. Suppose S generates X by common
perpendiculars and lies in the three coordinate planes of F.
Through order 31 generation here follows from
[064g](../island-skeleton/064g-through-thirty-one.md) since each
axis has at least two blockers.

Use the squared-cosine fields K of X and L of S. Assume **K ≠ L**.

**Theorem, by hand.** In F coordinates, join two interiors when
they form a basis with a plane ray. This graph is a union of
**induced paths** in the perpendicularity graph of the interiors.
The plane labels along each path alternate between two labels.
There are exactly

    m = N − 2 − s − T

paths. We have **m ≥ 3**, with **m ≥ 4** unless at least two
axes of F occur in other bases. In particular

    s + T ≤ N − 5.

There is no upper bound on N here. The restriction to generators
is used only to turn a loss of field into two actual placements.
Through order 30 there is no need to test s ≤ 6 by
[064p](../island-skeleton/064p-blockers-by-octants.md) and
[097b](../six-choices/097b-six-blockers-through-thirty.md).
Together with [107n](107n-one-interior-gives-the-field.md) the
bound s + T > N − 5 guarantees exact field recovery for **any**
generating one-miss choice through order 30.

## 1. Three ways of comparing placements

Write A,B,C for the planes normal to the first, second, third
axis. A non-axis plane ray in S is called a blocker. Every basis
except F is either

* an old pair, consisting of a blocker, its perpendicular mate in
  the same plane, and the axis, or
* a side, consisting of a blocker and two interiors, meaning rays
  with no zero coordinate in F.

Indeed every such basis has a blocker and two perpendicular
plane rays always complete to the axis. The mates in old pairs
cannot occur on sides. Since all rays are in bases, there are
no further plane rays. If there are q old pairs the number of
interiors and sides are

    n = N − 3 − s − q,        R = T − 1 − q.

Every interior belongs to a side. By the closed-octant argument
of [107j §1](107j-seven-at-thirteen.md) each plane has side
blockers of both signs.

There is a second real placement, with the same labelled
perpendicularities and with all squared cosines in S unchanged.
Indeed S spans since it contains two blockers per plane.
By generation K is obtained by adjoining the signed triangle
products within S as in
[064h §1](../island-skeleton/064h-a-small-field-without-a-cap.md).
Its degree over L is two by
[049l](../fields/049l-signs-on-an-independent-set.md). Apply
[049d](../fields/049d-real-embeddings-and-one-generator.md) to
the other embedding.

As in [107k §3](107k-an-interior-and-the-field.md), all squared
blocker coordinates in unit normalisation are unchanged. Some
plane has at least three blockers, so two slopes there differ
in absolute value and the ratio test applies. Thus in each plane
the slopes of the blockers are unchanged or all change sign,
since their relative signs follow from the within-plane squared
cosines. The mates follow the same rule. We can reflect coordinates
to align any two of the planes. The third must then have its slopes
negated, since agreement on S forces agreement throughout X.

Give an interior type AB if it stays fixed as a ray when A and
B are aligned. Define AC and BC similarly. These types are
exclusive. Going between two alignments reflects one coordinate
up to a global sign. An interior cannot stay fixed under such
a reflection. Call the interiors without a type untyped.

* A typed interior cannot be perpendicular to a ray of the
  remaining plane. In its own alignment one of the two nonzero
  terms of the dot product would change sign.
* Interiors of different types cannot be perpendicular. After
  the alignment change just one of the three nonzero terms
  would change sign.
* An interior with neighbours in two different planes has
  their type, by uniqueness of the common perpendicular.
* In a side, if one interior has a type the other has the same
  type. Its blocker belongs to one of the aligned planes and
  gives the other interior by a common perpendicular.

Consequently any untyped side forms a path of length one. Its
two interiors have no plane contact except their own blocker.
They cannot contact an interior of a type containing their
blocker's plane, since the two neighbours would determine them
in that alignment. Each has at most one neighbour of the
remaining type, by the same uniqueness argument.

At a typed interior the possible side labels are the two
letters in its type, with at most one side of each label.
The side graph is a forest by
[033](../frame-skeleton/033-frame-forest.md). This proves the
path description, except for inducedness, and gives m = n−R.

## 2. A path has no chord

Consider type AB. Scale each interior to (x,y,1). A side in A
changes x to −(1+y²)/x, and a side in B changes y similarly.
Take a path starting with A, interchanging axes if necessary.
At vertex i starting at zero the pair (|x|,|y|) has form

    (uᵢ,uᵢ₊₁) for i even,      (uᵢ₊₁,uᵢ) for i odd,

with positive uⱼ satisfying

    uⱼ₋₁ uⱼ₊₁ = 1 + uⱼ².

The quantity (1+uⱼ²+uⱼ₊₁²)/(uⱼ uⱼ₊₁) is constant and greater
than two. Write it as 2 cosh t with t > 0. Then

    uⱼ₊₁ + uⱼ₋₁ = 2 cosh(t) uⱼ,      uⱼ = cosh(c+jt)/sinh t.

For the last formula solve the linear recurrence. The two
exponential coefficients have product 1/(4 sinh² t) by the
first recurrence, and are both positive.

Two distinct x slots along the path have product in absolute
value strictly greater than one. Here a slot consists of both
ends of a B side or just one endpoint of the path if the B
side is missing there. Indeed the slots use distinct even
indices j and

    uⱼ uⱼ₊₂ₖ = uⱼ₊ₖ² + (sinh(kt)/sinh t)² > 1       for k ≥ 1.

The same applies to y slots using odd indices. Thus no two
normal rays in one plane touching this path can be mates,
since their slopes would have product −1.

Distinct vertices at even distance have both coordinate
products greater than one in absolute value and of the same
sign. This excludes perpendicularity. At odd distance d the
two products have opposite signs and the difference of their
magnitudes has absolute value

    |uᵢ uᵢ₊d₊₁ − uᵢ₊₁ uᵢ₊d| = sinh(dt)/sinh t.

This is greater than one for d > 1, proving inducedness.

One further consequence is useful. A fixed blocker can occur
in at most two side positions along one path. Equal absolute
values at distinct indices require symmetry about the single
point −c/t. Equal signed values in one plane also require side
positions differing by a multiple of four.

## 3. Pairs of paths of the same type

On two paths of type AB one can select alternating interiors
on each to hit every side, with no perpendicular pair among the
choices. Indeed on a path the sign of xy alternates. Choose the
**same sign** on both paths.

To see why one sign works, consider a perpendicular pair across
the paths with xy of the same sign at both ends. Then xx′ and
yy′ are both negative and

    |xx′| + |yy′| = 1.

If two such pairs forbid opposite signs, their endpoints on
each path are distinct. Multiplying the inequalities |xx′| < 1
for the two pairs shows that on one path the two endpoints
belong to one x slot. They are therefore adjacent by a B side.
The same reasoning for y forces adjacency by an A side on the
other path. This makes a four-cycle of perpendicularities,
impossible by uniqueness of the common perpendicular. The
remaining choice works by §2.

The slot argument also shows that at most one old pair in B
can have one member touching each of these two paths. For
two different such pairs the two products |xx′| would be one.
The two slots on each path are distinct by uniqueness of the
normal at an interior, contradicting §2.

## 4. Counting paths

Each plane must occur among the labels of typed sides. If A
did not, select the first axis, keep the blockers in B and C,
and choose one leaf of each A side with squared first coordinate
at least 1/2 after normalisation. Such a leaf exists since the
axis belongs to the span of that side. These leaves have no
contacts with the retained blockers by §1. Two chosen leaves
from different sides cannot be perpendicular. Equality at 1/2
would put the axis in their span and make them opposite leaves
of the very same side. This would give a colouring.

At least two types must therefore occur. If m = 2 they are,
say, AB and AC. Each member of an old pair must have an interior
neighbour by minimum degree three. Both would need to touch the
same path if their plane were B or C, contrary to §2. Hence
all old pairs are in A. Select the first axis and alternating
interiors on each path. This meets every basis independently.

Finally suppose m = 3 and all old pairs use at most one plane.
Select its axis, or any axis when q = 0. It remains to select
interiors hitting the sides independently.

* If the three paths are typed, at most two have the same type.
  Apply §3 to those two and alternate freely on the other paths.
  Different types have no contacts.
* Otherwise the two typed paths have different types. Choose
  either leaf of the untyped side. It has at most one contact
  in the typed paths by §1. Alternate on each path, avoiding
  that neighbour.

This completes the proof. In particular the equality m = 3
through order 30 would require q ≥ 2 and n ≥ 16 by
[095e](../frame-skeleton/095e-fifteen-interiors-need-a-basis.md),
since there is no interior basis. Thus s ≤ N−21 there.
