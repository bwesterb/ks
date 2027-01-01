# Two-edge paths in the box case

Use the notation of [101j](101j-box-mates.md). In particular
the four box diagonals D are pairwise nonperpendicular, and
all required bases are level. Select D and delete every
blocked slot in the residual bases.

**Theorem, by hand.** Among the resulting requirements of
size one or two, each singleton is disjoint from all others,
and the pairs form isolated edges and disjoint **paths of
two edges**. Each path is symmetric under reflection across
one of the three coordinate planes. Its centre is on that
plane and its two ends are interchanged.

**Consequence, partly computer-assisted.** Suppose each
diagonal occurs in at least three required bases. Through
**31 covered rays**, uncolourability forces a singleton after
selecting D. Its available ray is one of the explicit
directions of [101j §4](101j-box-mates.md#4-two-consequences-for-unequal-boxes).
In particular, for a full-rank test under these multiplicity
and order hypotheses, quartic rank is ten if no basis with
exactly two blocked slots avoids D.

## 1. The repeated slot lies in a coordinate plane

Suppose an available ray U = (X,Y,Z), taken unit, occurs in
two distinct residual bases, each containing a blocked slot.
Take one such blocked slot from each. Their blocking labels
are distinct since a blocked slot at U with label i is the
unique common perpendicular of U and dᵢ. Arrange the labels
to be 1 and 2, using sign changes and relabelling coordinates.
We claim that X = 0.

Write hᵢ = U·dᵢ and put x = AX, y = BY, z = CZ. In the
basis with the slot blocked by dᵢ the other slot besides
U is parallel to dᵢ−hᵢU. Thus (1) of 101j gives

    0 = Eᵢ = [(P(U)−pqr)(1−hᵢ²) + ∏_{j≠i}(dᵢ·dⱼ−hᵢhⱼ)] / hᵢ.

This holds for i = 1,2. The divisions are legal since U
is available and is no diagonal. Adding gives

    0 = E₁+E₂ = 4x [−P(U)+2a(x²−y²−z²)+4abc−qr].              (1)

For instance in the product for i = 1 the three factors
are p−h₁h₂, q−h₁h₃, r−h₁h₄, and for i = 2 change
y,z to −y,−z. Use a+b+c = 1 in the expansion.

Suppose X ≠ 0. By the phase test in
[101j §2](101j-box-mates.md#2-a-phase-test-at-a-repeated-slot),

    (b−c)X² − (a+c)Y² + (a+b)Z² = 0.

With t = X² this gives

    Y² = [1−c−(1−b)t]/(1+a),      Z² = [1−b−(1−c)t]/(1+a).

Insert these into the bracket of (1), using
P(U) = (x²−y²−z²)²−4y²z². The bracket becomes

    4a(t−a)[1−(2+a)bc−(a+bc)t]/(1+a)².

The new bracket is positive since

    1−a−(3+a)bc ≥ (1−a)[1−(3+a)(1−a)/4] > 0.

Thus t = a, which gives Y² = b and Z² = c, making U
a diagonal. This contradiction proves the claim.

## 2. A path stops at either end

A coordinate axis cannot be an available slot in a residual
basis with a blocked slot. For example the common perpendicular
of the first coordinate axis and any diagonal is also the
common perpendicular of two diagonals. It cannot occur in
a residual basis.

If either basis in §1 had two blocked slots, either one
could be used in the claim. The two choices of label in that
basis and the label in the other must all be distinct. So U
would lie in two different coordinate planes and would be
a coordinate axis. This proves the assertion about singletons.

For two size-two requirements as in §1, write U = (0,Y,Z).
The two other available slots are parallel to

    ( A, ZL,−YL),     ( A,−ZL, YL),      L = BZ−CY.

Indeed these are the projections of d₁,d₂ perpendicular
to U. Here L ≠ 0, since otherwise the bases agree, and
YZ ≠ 0 by the coordinate-axis exclusion. Thus neither
of these slots lies on a coordinate plane, so neither
can belong to another size-one or size-two requirement.
Also reflection in X = 0 interchanges their rays.
This proves the path theorem.

## 3. A small graph check

Use any graph without a cycle of length four. Require an
independent set hitting a list of triangles, isolated edges
and two-edge paths, where both edges of each path must be
hit. The edge and path components are disjoint from one
another and none of their edges lies in a graph triangle.
Let n count covered vertices. If some path occurs, an
independent transversal exists for n ≤ 7.

It also exists for n = 8, subject to the following provisos.

* If two paths occur, their centres have no neighbour
  on the other path.
* In the case of two paths and one isolated edge, exclude
  two disjoint triangles each using an end of each path
  and an end of the edge.

For verification run [check_box_paths.py](check_box_paths.py)
with Python 3.10 or later and assertions enabled,

    python3 check_box_paths.py

This uses the method of [101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays)
with the stated components in place of the matching. Require
all graph triangles. Generate them before any other new edges,
skipping duplicate labelled graphs, then branch on a surviving
transversal by trying all permissible edges within it. As
before, new triangles require pairwise distances at least
four before insertion, and any further edge must also join
vertices at distance at least four. A forbidden cross-contact
from a path centre is pruned in the eight-vertex test. If
there is no surviving transversal, check that the asserted
pair of triangles occurs. The two triangles together cover
vertices 0,1,2,4,5,7 in the checker, with bit mask 183.
Here are n, the number of covered graphs before adding
extra edges, the number of visits in the extra-edge recursion
and the number with the asserted two-triangle obstruction.

    3 1 1 0
    4 0 0 0
    5 4 5 0
    6 8 10 0
    7 94 114 0
    8 391 567 4

## 4. Counting through 31 rays

Assume no singleton. Use k,s,e as in 101j, so k ≥ 12 counts
required bases through D, s ≤ 6 counts doubled normals and
e counts blocked rays outside these k bases. The number n
of available rays in residual requirements satisfies

    n ≤ 31−4−2k+s−e ≤ 9.

Every required edge here lies in no triangle of available
rays since its unique completion is blocked. With no paths,
[101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays)
gives an independent transversal. With paths use §3.
At n = 9 we have k = 12, s = 6, e = 0, which precludes
any path by [101j](101j-box-mates.md). At n = 8 we need
only check the two provisos for two paths.

Two paths cost four distinct blockers in residual bases,
all subject to the restriction of 101j §4. Hence

    4 ≤ 2(k−2s)+e,     8 ≤ 27−2k+s−e.

This forces k = 12, s = 5, e = 0. Each diagonal belongs to
three bases. The five doubled normals use ten of the twelve
bases, leaving just one free basis at each of the two
diagonals whose common normal is not doubled. The four
blockers must therefore occupy all four free slots. Both
paths use a blocker at each of these two diagonals.

At either diagonal d these blockers are perpendicular.
An available ray from one corresponding edge has nonzero
component on d and its remaining component lies along the
other blocker. Hence its scalar product with any available
ray from the other corresponding edge is the product of
their components on d, nonzero. Since each path centre
belongs to both of its edges this proves the first proviso.

For the second, both paths have the same pair of labels.
The same coordinate reflection exchanges the ends of each.
If the forbidden triangles occurred, their remaining
vertices, the ends of the isolated edge, would also be
exchanged by the reflection by uniqueness of the common
perpendicular. Thus their span contains the axis normal to
the reflection plane, and the blocked ray completing the
edge lies in the reflection plane. A ray in this plane
perpendicular to a diagonal is perpendicular to two diagonals.
This is impossible for a residual blocker.

The independent transversal therefore exists. Adjoining
it to D proves colourability as claimed.
