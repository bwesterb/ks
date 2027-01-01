# Fifteen interiors need at least four trees

Choose any orthonormal frame in real dimension three. The
interiors are the rays off all three coordinate planes.
Put an edge between perpendicular interiors x,y whenever
their span contains a coordinate axis. Call these edges
**sides**, even if the ray normal to that span is absent.
They form a forest by [033](033-frame-forest.md).

**Theorem, computer-assisted.** Suppose a KS system on at
most 30 rays has exactly 15 interiors in this frame, the
minimum allowed by [047f](../interior/047f-fourteen-interiors.md).
Then there are **at most 11 sides**. Equivalently, the side
forest has at least four components, counting isolated
vertices.

There is also a statement independent of overall order.
Take any 15 interior rays. Suppose every one belongs to
a side or to an orthogonal triple of interiors. If there
are at least 12 sides, then **even adding arbitrary rays
on the three planes gives a colourable system**.

In particular, at a basis where the degree-sum bound
of 047f is attained, at most eleven bases disjoint from
it can contain a ray on one of its planes. The limit
also counts sides whose normal has yet to be added.
The result does not exclude fifteen interiors in general.

## 1. Completing the planes

Use [047 §1](../interior/047-twelve-interior-rays.md).
Add the axes and, in each plane, the normals of interiors
and their perpendicular mates. A colouring here suffices
for any choice of further plane rays.

Form G on the fifteen interiors using all sides and all
three edges of each interior triple. Other perpendicular
pairs among interiors are **not** put in G. The sides
are exactly the edges outside triangles. They have
maximum degree three, one possible edge per label, where
the label is the axis in the span. G has no four-cycle.

The second statement has no isolated vertex of G by
hypothesis. For the first, pass to a ray-critical subset.
It still has all fifteen interiors by 047f. Each belongs
to a basis since otherwise we can restore it at zero.
That basis contributes a side or an interior triple. This
proves the reduction to the second statement.

## 2. Using the roots before placing rays

The new step uses the geometry of [095 §§2–3](095-a-measure-on-the-leaves.md).
Orient each side towards the endpoint with squared
coordinate at least 1/2 in its label, breaking a tie
arbitrarily. Each tree has just one root with all arrows
directed away from it.

For each pair x,y in a common tree joined by a triangle
edge of G, the root must lie both beyond the first step
from x towards y and beyond the first step from y towards x.
Intersect these subtrees over all such pairs. If empty
we can exclude G **before** assigning any octants.
If an edge separates a vertex x from every possible root,
and is incident to x, its arrow enters x.

Once octants are assigned the side labels are known.
Propagate forced arrows as follows.

* An incoming arrow at x forces all other edges out of x.
* If label i enters x and x,y are perpendicular outside
  the forest, no edge of label i can enter y. If such a
  side exists at y it points away from y. Indeed equality
  would force x,y to be side neighbours themselves.
* For an incoming i at x require |xᵢ| larger than both
  other absolute coordinates, even if its square is 1/2.
  In cyclic order i,j,k this gives lⱼ(x) < 0 < lₖ(x)
  for lᵢ(x) = log |xⱼ/xₖ|.

The last comparisons seed the signed orders of
[047d](../interior/047d-orders-of-signed-log-ratios.md).
There is also an early acyclicity check using the
comparisons of [047 §2](../interior/047-twelve-interior-rays.md)
on vᵢ(x) = sign(xⱼxₖ) lᵢ(x). For positive sign at x
the incoming strict comparisons at x are from neighbours
with exceptional coordinate j in the products of the
two rays. For negative sign they are from those with
exceptional coordinate k. Merge the incoming lists at
the endpoints of each i-side since they have equal vᵢ.
Each of the three directed comparison graphs has to
be acyclic. The computation uses no floating-point logs.

## 3. Finite check

Use [side_graphs.cpp](side_graphs.cpp) to start with all
forests of maximum degree three up to isomorphism. Add
one isolated vertex or one leaf at a time. This gives
4,559 forests at fifteen vertices. Retain the desired
number of sides. Now repeatedly add a triangle on three
vertices at pairwise graph distance at least four
(including infinite distance). Only graphs with no
isolated vertex are output.

This is exhaustive. In the target G remove the edges
of any one triangle. A remaining path of length two
between its vertices would give two common normals in G.
One of length three would give a four-cycle. Thus the
triangle could be added back by the rule. Isolated
vertices are interchangeable, so for a given number of
them in a triangle use the first such vertices in order.
The program merges isomorphic graphs by sorting component
codes, using adjacency bits after partition refinement and
individualisation. With the size of each component m
written in m bits as m−1 zeros then a one, the key uses
at most 1+15+105 = 121 bits.

For a separate count I used nauty geng with arguments
`-d1f 15` to generate 95,080,504 graphs, discarding
those whose edges outside triangles fail to form a
forest of maximum degree three. The generators agree
by both side and triple counts, 25,780,730 graphs in
total over all side counts.

After [the root test](root_test.hpp) and
[the labelled deductions](forced_directions.inc), use the
same completion search as in 047f. It assigns octants,
tests the three orders, and adds further perpendicularities
or projection equalities to prevent every possible choice
of one axis and independent interior ones. The necessary
relations in each remaining record undergo exact log
elimination and then the squared-cosine interval test
on their plane graphs. Only the dimensions and input
lengths of those last stages change.

| Sides | G | After root test | Relation records | After log test | After intervals |
|---:|---:|---:|---:|---:|---:|
| 14 | 630,634 | 355,835 | 0 | 0 | 0 |
| 13 | 2,239,398 | 1,746,533 | 485 | 19 | 0 |
| 12 | 4,123,004 | 3,672,156 | 113,771 | 17,110 | 0 |

Run [side_order.py](side_order.py) with assertions enabled
and a C++20 compiler supporting unsigned 128-bit integers.

    python3 -B side_order.py

Use `--sides 14` for the shortest run. The signed orders
use 30 bits per set. The 105 bits for each set of pair
relations fit in one 128-bit word. There is no reliance
on the search through order 28 or 29.
