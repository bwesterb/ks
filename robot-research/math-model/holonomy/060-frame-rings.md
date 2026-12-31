# A simple ring that cycles all three axes

The starting point is the other model's suggestion, passed on by the
author, to view bases as points and the bases through a ray as a loop.
Here is a consequence of that description and the connectivity of a
minimum system. All rays are real and three-dimensional.

**Theorem.** Take a minimum KS system. Keep each basis once and
complete each perpendicular pair outside the bases to a frame. Join
two frames whenever they share an original ray. For each such link
use the shortest rotation carrying the first unordered frame to the
second about their common ray, choosing either direction at a 45°
tie and the inverse for the reverse link.

There is a **simple cycle of distinct frames** whose transport cycles
the three axes. Its total absolute turning is **strictly greater
than 180°**. In particular it uses at least five turns. This holds
for **every** resolution of all ties.

The theorem also holds for any uncolourable system whose ray graph
is connected after deleting any two edges. In particular it applies
to a ray-critical system through order 31 by
[051](../connectivity/051-cuts-and-types.md). For minimum systems
see [the original proof of edge-triconnectivity](../../../paper/main.tex#L641).
If minimum means minimum among real systems, one can use 051 directly,
since the real 31-ray example bounds the minimum from above.

The cycle statement is a necessary condition. A cycle that permutes
all three axes does not by itself prove uncolourability. A colouring
need not respect a prescribed matching of the two axes other than
the common ray.

## 1. The frame space and its loops

Use the space of unordered orthonormal frames of **lines**. In
coordinates this is SO(3) modulo the 24 determinant-one signed
permutations. Measure distance by the smallest rotation angle
taking one frame to the other. The frames through a fixed ray
form a circle of circumference 90°, since a quarter-turn about
the ray returns the unordered frame. Two such circles for distinct
rays meet precisely for perpendicular rays, at their unique frame.

If the acute or right angle between v,w is θ, the minimum distance
of the two circles is

    min(θ, 90°−θ).

Indeed the image of v is either w or perpendicular to w. Conversely
one can rotate in their span while keeping the common normal fixed,
either taking v to w or taking v to the perpendicular to w in that
span. This confirms the maximum at 45°.

Complete the extra pairs of the finite system only once. The new
third slots need no new pair constraints. If their geometric ray is
the same in different frames, keep those **slots** separate. This
convention makes the one-per-frame problem equivalent to KS
colouring. The third slot simply receives one exactly when both
original endpoints receive zero. Distinct completed frames are
geometrically distinct, since two different pairs with the same
completion as a whole frame would already supply a basis of
original rays. Different frames share at most one original ray.

## 2. Why a swap alone is insufficient

Write H for the graph on frames. Each link carries a bijection of
the three slots taking the common ray to itself. For the argument
here either of the two possible bijections will do. In particular
there is no consistency assumption on different links at one ray.
Reverse a link by the inverse bijection.

If all closed walks based at one frame fix a **common slot**, choose
that slot and transport it along paths to all other frames. This
is independent of the path, by returning along the other path.
Every original ray is chosen either at all incident frames or at
none, since the transport fixes the common ray. This is a colouring.

Consequently the group of return permutations has no fixed slot.
For three slots this means it acts transitively. It contains a
three-cycle, since otherwise it contains at most one transposition
and fixes a slot. The next step obtains a **simple** cycle, important
if one wants to charge each frame only once.

## 3. From walks to simple cycles

The graph H stays connected after deleting any one frame. Removing
an extra frame only removes one edge of the ray graph. Removing a
basis frame removes the three edges of a triangle. Any cut contained
in a triangle uses at most two of its edges. Thus the remaining ray
graph is connected in either case. Reading its paths as sequences
of incident frames gives the desired connectivity of H.

Here is the graph lemma used in both versions below.

**Lemma.** On a connected finite graph with at least three vertices,
connected after deleting any vertex, give three slots to each vertex
and inverse bijections to the two orientations of each edge. If no
simple cycle induces a three-cycle, one can choose one slot at
every vertex consistently across all edges.

If all simple cycles give the identity, the same is true of all
closed walks by splitting at repeated vertices and cancelling
backtracks. Otherwise start with a simple cycle whose permutation
is a transposition. Transport its fixed slot around the cycle.
Between any two distinct vertices of the cycle the two arcs give
different bijections, both respecting these choices.

Grow the subgraph while retaining the choices and this two-path
property. Add a path whose distinct endpoints a,b are already
present and whose internal vertices are new. A missing edge between
old vertices is allowed. As long as vertices are missing there is
such a path through a missing component, since a single attachment
would disconnect the graph upon its deletion.

Let P,Q be the two distinct old transports from a to b given by
simple paths. They differ by a transposition because they respect
the chosen slots. The new path transport U must agree with P or Q.
Otherwise both comparisons with U give nonidentity permutations of
simple cycles. Neither can be a three-cycle by assumption, so both
would be transpositions. This is impossible by parity since P and Q
have opposite parities. The choices therefore extend.

For a new vertex and an old vertex, follow the new path to an
endpoint different from the old vertex and use its two old paths.
For two new vertices, use the two outside portions of the new path
and the two old paths from a to b. In each case the paths are simple
and their transports differ. This proves the invariant, and the
construction ends with the claimed choices on the whole graph.

Apply the lemma to H. Part 2 excludes the choices. Hence some
simple frame cycle induces a three-cycle.

## 4. Turns and a version with distinct pivot rays

The ordinary rotation distance to a three-cycle of axes is 120°.
Tracking the axes separately already gives 135°. Each must travel
at least 90° and a turn moves only two axes. The stronger result
[060b](060b-half-turn.md) gives at least 180° for any sequence of
rotations about current axes. Equality would return to the same
unordered frame after the first of two quarter-turns, impossible on
the simple cycle. This proves the theorem.

For another version, put one auxiliary three-slot vertex at every
original ray v. At each incidence of v with a frame F, choose any
bijection of the frame slots to the auxiliary slots sending v to
slot zero. These choices give two possible maps per incidence.
Use their composites to transport through v. Thus all transports
through one v are now coherent. The resulting turn from one frame
to the next through v has a unique representative of absolute
angle **less than 90°** giving the prescribed matching. It need
not be the shorter of the two matchings.

The bipartite graph of rays and frames stays connected after
deleting one vertex. For a frame use the argument of §3. For a
ray use connectivity after its deletion in
[051](../connectivity/051-cuts-and-types.md). Each remaining
frame still has an original ray. Again a consistent choice colours
the system. Apply the lemma to this graph. We obtain a simple
cycle of frames **and distinct original pivot rays**, cycling the
axes with total turn greater than 180°. Successive pivots are
perpendicular and determine the intervening frame. There are at
least five pivots. A triangle would use the same frame repeatedly
and a quadrangle of rays is impossible.

The two versions have different strengths. The first always uses
shortest turns, with no assurance of distinct pivots. The second
has distinct pivots and works for any coherent incidence maps.
They coincide in strength if the short maps through each ray can
be chosen coherently, for example when all incident frames lie in
a closed 45° arc on that ray's circle.

## 5. An exact finite reformulation

Under the two connectivity assumptions above, colourability is
equivalent to the **existence** of a choice of the incidence maps
in §4 with no simple cycle acting by a three-cycle.

For one direction use the lemma and take the rays at which the
auxiliary vertex chooses slot zero. Conversely extend a colouring
to every completed frame and let its chosen slot be the one. At
each auxiliary vertex choose slot zero if the ray is selected,
slot one otherwise. At each incidence the map can take the chosen
frame slot to the chosen auxiliary slot while still taking the
incident ray to zero. This fixes a slot on every closed walk.

Thus one can work with binary choices at incidences and forbidden
patterns on simple rings. This gives another way of distributing
the type constraints in the original problem. By itself it does
not supply a lower bound of 31.
