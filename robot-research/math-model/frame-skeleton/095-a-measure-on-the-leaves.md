# A measure on the leaves of the side forest

Fix an arbitrary orthonormal frame in real dimension three.
An interior ray has all three coordinates nonzero. Put
pᵢ(x) = xᵢ² for a unit representative. Connect perpendicular
interiors x,y by a side of label i when eᵢ lies in their span.
Use any subset of these sides. In particular we can use all of
them without requiring the plane normals to occur in the system.
By [033](033-frame-forest.md) this graph is a forest.

**Hand results.** The three squared coordinates at every vertex
of one tree are the probabilities of the three directions to a
*single random leaf*. A further perpendicular pair inside this
tree forces the location of its root. In particular, if the
path between the two rays starts and ends with the **same**
label, they cannot be perpendicular. Even before labelling
the sides there is an intersection test on subtrees, in §3.

This also gives an averaging test for uncolourability in §4.
It works for arbitrary frame and system sizes. The averaging
test on its own does not give a new lower bound on the order.

## 1. One probability measure per tree

At x add a leaf for every label absent from its incident sides,
joining it by an edge of that label. Each old vertex now has
three incident edges, one of each label. Give the new leaf
at x of label i mass pᵢ(x). There are m+2 leaves for m old
vertices.

These masses are positive and sum to one. Indeed the three
numbers sum to one at each old vertex, and across any old
side xy of label i,

    pᵢ(x) + pᵢ(y) = 1.                                          (1)

The m−1 sides thus account for m−1 out of the total m.
For the same reason the mass in the branch leaving x
along i equals **pᵢ(x)**. For a side towards y sum over
the old vertices in that branch. The uncounted entry at
the cut is pᵢ(y), leaving mass 1−pᵢ(y).

Thus a random leaf simultaneously assigns each old vertex
the label of its first step towards that leaf. The marginals
are exactly the squared coordinates. For every side of
label i, exactly one endpoint gets i.

This description also has a converse on a single tree. Give
the leaves any strictly positive masses of sum one. Read
off the branch masses pᵢ(x). These give the squares of
unit vectors obeying the prescribed sides if and only if for
each i-side xy, with other coordinates j,k,

    pⱼ(x) pₖ(y) = pₖ(x) pⱼ(y).

Indeed (1) holds by the cut. The displayed equality makes the
remaining two proportions agree. Start with arbitrary signs at
one vertex, then change just the sign of i across each i-side.
The resulting unit vectors at x,y are perpendicular and span
eᵢ. A tree has no consistency condition on the signs. This
converse enforces just the specified sides. Other incidences
and distinctness can be checked separately.

## 2. A right angle forces both end coordinates above one half

Consider the unique path

    x = x₀, x₁, …, xₛ = y,         s ≥ 2

with first label i and last label j. If x ⟂ y then

    pᵢ(x) > 1/2,       pⱼ(y) > 1/2,        i ≠ j.                 (2)

To see this, assume pᵢ(x) ≤ 1/2. Across a step at a with
current square u in that coordinate, the new square is 1−u
and all other squares are multiplied by u/(1−u). Thus the
first step does not increase the other squares. All later
steps start with a square strictly below 1/2 in the changing
coordinate, since consecutive labels differ.

The square in coordinate j just before the last step is at
most pⱼ(x). Indeed a step at j followed by a different step
decreases the square in j strictly across the two steps.
If the two initial squares are u,v respectively, the new
square in j is

    u v / (1 − u v/(1−u)) < u

since u+v < 1. Pair off each earlier j-step with its successor.
The remaining steps do not increase j. Consequently

    pⱼ(y) ≥ 1−pⱼ(x).

Perpendicularity gives the reverse inequality by projection of
eⱼ. Equality would say that x,y are j-side neighbours.
But y already has the j-side neighbour xₛ₋₁, which is different
from x. This is impossible by uniqueness of the other line in
the plane spanned by y and eⱼ. Reversing the path proves
both strict inequalities of (2). The projection inequality
now gives i ≠ j.

There is an alternative way to see the last conclusion from
§1. If both end labels were i, the two branches of label i
would together contain all leaves and overlap in positive
mass at an internal vertex, giving pᵢ(x)+pᵢ(y)>1.

## 3. Where the root can be

Orient each side towards the endpoint with square at least 1/2
in its label, breaking a tie arbitrarily. No vertex receives two
arrows because all three squares are positive. Counting arrows
shows that there is a unique vertex receiving none, the root.
Every arrow points away from it.

For a perpendicular pair x,y as in §2 **the root lies in the
branch from x towards y and the branch from y towards x**.
This follows directly from (2). Equivalently, the closest point
to the root on the path from x to y is strictly internal.
Intersect all these allowed subtrees. An empty intersection
excludes the entire diagram without computing the labels or
placing any ray. For example, two further perpendicular
neighbours of x in different branches at x are impossible.

There are cheap further tests once the labels are known.

* If the intersection lies on one side of an edge, its
  orientation is forced. A vertex receiving label i forces
  every other incident side outwards.
* Two perpendicular vertices outside a common side cannot
  both receive the same label i. That would give equality
  in the projection bound and make them i-side neighbours.
  Even if we omitted their side, an incoming i-side at
  either endpoint is already a different i-side there.
* Receiving i forces |xᵢ| strictly larger than each other
  absolute coordinate. This gives two strict comparisons
  in the [signed logarithm test](../interior/047d-orders-of-signed-log-ratios.md),
  even when the square equals 1/2.

The first two tests, including the at-most-one rule at each
vertex, use only clauses of length at most two on the edge
orientations. Equivalently, one can choose one root per tree
with these restrictions. These are necessary tests.

## 4. Averaging over leaves with a cost for each wrong colour

Use all perpendicularities and all geometric bases of a finite
system. Assign labels 1,2,3 to the rays. A perpendicular pair
gets weight two if it belongs to a basis, one otherwise. Pay
this weight when the two labels coincide.

In a KS system the payment is **at least three** for every
labelling. Each of the three label classes must miss a basis
or contain a perpendicular pair. The number of labels missing
from a basis is at most the number of equal-label pairs in it.
A pair occurs in at most one basis. This proves the bound.

Draw a leaf independently in each tree and label the interiors
as in §1. Label present axes by their own indices. For an
interior perpendicular pair x,y let P(x,y) be its probability
of equal labels. The complete formula is

    0                                  on a side used in the tree,
    pᵢ(y) + pⱼ(x)                      in one tree off its sides,
    Σₐ pₐ(x) pₐ(y)                     in two different trees.

In the middle line i,j are the two end labels of the path in
§2. To give both vertices i it suffices to give y that label,
because all such leaves lie beyond y as viewed from x.
Likewise for j. The branches of the third label are disjoint.

For each non-axis ray h in the coordinate plane perpendicular
to eᵢ, let Wₕ(a) be the total weight of its pairs with interiors
currently labelled a. Group h with its perpendicular mate h′
in the plane, using zero weights for an absent mate. With j,k
the other two labels the least payment from this group using
the two labels once each is

    C(h,h′) = min(Wₕ(j)+Wₕ′(k), Wₕ(k)+Wₕ′(j)).

No perpendicularities between non-axis plane rays in different
planes are possible. The plane choices can therefore all be
made independently after observing the leaves. Writing w for
the pair weights gives the necessary inequality

    3 ≤ Σ_{interior x ⟂ y} w(x,y) P(x,y) + Σ_{groups} E C(h,h′).

Each unordered pair is counted once. To evaluate one expectation
it suffices to draw leaves in trees touching that group. A weaker
bound replaces each W inside the minimum by its mean, obtained
by using the corresponding squared coordinate of each interior.
One can also use deterministic leaves or correlate the choices
in different trees, recomputing the last line of the formula
for P. The same lower bound on the total payment applies.

## 5. The constant three is sharp

In [Conway–Kochen 31](../../experiments/local-minimality/ck31.txt)
number the rays 1 to 31 in file order after the first line.
Here is a labelling obtained from one leaf of each of the
four trees of size three and the plane choices above.

    3 3 2 2 3 3 2 2 1 1 1 3 3 1 1 1 3 3 2 2 2 3 3 2 2 2 1 1 1 1 3

All bases have three different labels. The only equal-label
perpendicularities are the extra pairs (14,29), (8,19), (5,12)
in labels 1,2,3 respectively. This is a pointwise equality,
with the leaves chosen deliberately. The independent random
leaves with their squared-coordinate masses usually pay more.

In general a payment of three in a KS family is possible only
in one of two ways. Either the same description holds with one
extra pair of each label, or one basis has labels a,a,b and
the sole other equal-label pair is an extra pair of label b.
Indeed the missing and repeated labels at that basis already
account for a and the third label. Some conflict must still
prevent choosing b. In particular with all bases properly
labelled, each of the three exceptional pairs in the first
case is individually essential for uncolourability.
