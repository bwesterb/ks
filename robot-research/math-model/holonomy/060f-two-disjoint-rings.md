# Two disjoint rings in every real KS system

**Theorem.** In any finite uncolourable system of real rays in
dimension three there are two simple rings of frames that cycle
the axes, with disjoint sets of pivot rays and disjoint sets of
frames at which they change pivot. On **each** ring all turns
can be shortest except possibly two adjacent turns. The exceptional
positions can be specified anywhere on their ring, provided they
are adjacent. All turns have absolute length less than 90°.

In the continuous space of unordered frames, the two closed paths
are individually simple and share **no arc**. They may cross at
isolated points. Each costs strictly more than 180° by
[060b](060b-half-turn.md). A shorter proof that only charges
different directions would already give ten directions, since each
ring uses at least five.

The qualification about two turns matters. We obtain two rings
when we can choose how to go around the circles. [060](060-frame-rings.md)
gives one ring with **all** turns shortest, even for prescribed
choices at 45°. Whether one always gets two disjoint rings under
that stronger convention remains open here.

## 1. Why no two rays can hit all incidence cycles

We can impose every geometric basis and perpendicular pair and
pass to a ray-critical subset. Its frames, including a separate
completion of every extra pair, are also frames of the original
system as geometric points. The bipartite graph I joins original
rays in this subset to their incident frames. Extra frames have
degree two and bases have degree three. Every ray belongs to a
base, or it can be restored at zero. Every ray belongs to at least
two frames, or it can be restored in its unique base according as
the two mates are both zero or not. The graph is connected by
criticality.

Each base gives a distinct degree-three vertex. There are at least
nine of them by the elementary cap argument. For a uniform unit p,
the rays with |p·x| > 1/√2, using unit representatives, are
independent. Each basis is missed with probability 3/√2−2, and
eight times this is less than one.

In fact deleting **all rays on any one plane** from I leaves a
cycle. Suppose the result were a forest. Take a unit normal p to
the plane. Give each ray the marginal probability (p·x)² of being
selected. The deleted rays have probability zero. The probabilities
in each basis sum to one. In each extra pair they sum to at most
one, the residual probability going to the third, local slot.

On a forest these distributions can be realised simultaneously.
Root each tree anywhere. At a root ray use its marginal, and at
a root frame use its one-slot distribution. When reaching a frame
from a ray, sample its slot conditional on the known value of that
ray. This gives each newly reached ray the right marginal, by the
law of total probability. Conditions of probability zero never
arise. At a ray reached from a frame use the value just sampled
for all its children. The result gives a colouring, a contradiction.
In particular **no two rays** can meet all cycles, since they lie
on some plane. Compare the stronger odd-hole statement in
[052](../odd-holes/052-odd-holes-after-every-plane-cut.md).

## 2. Two disjoint incidence cycles

Suppress every maximal chain of degree-two vertices of I to an
edge, retaining both endpoints. The result K is a connected
multigraph of minimum degree at least three, with at least nine
vertices. A loop or two parallel edges are cycles. Disjoint cycles
in K lift to disjoint cycles in I. Conversely I is obtained by
subdividing edges of K, so any cycle in I projects to a cycle
of K. Every vertex of K of degree at least four is a ray.

Suppose K has no two vertex-disjoint cycles. We may assume K has
no loop, since a vertex carrying a loop would meet all cycles,
handled by the last argument below. Use
[Lovász's classification, as stated by Kierstead et al.,
Theorem 3.1](https://kostochk.web.illinois.edu/docs/2017/jctb17ky.pdf#page=24).
Here is how all four cases fail.

* K cannot be the complete graph on five vertices.
* For a wheel with possibly multiple spokes, the hub has degree at
  least eight, so is a ray. Removing it leaves just the rim. Its
  lift contains a ray, so two rays meet all cycles.
* For a complete bipartite graph with parts of size three and
  |K|−3, with possible additional edges on the three-vertex side,
  the three vertices on that side have degree at least six. They
  are rays. After deleting two of them only a star remains.
  The added edges in this case have distinct endpoints.
* For a forest with one vertex added, this vertex meets all cycles.
  If it is a ray we are done. If it is a frame, remove two of the
  rays incident with it in I. It now has degree at most one, so
  again every cycle has been hit.

The last three cases all contradict §1. This proves that I has
two vertex-disjoint cycles.

Read each as a polygon on its pivot rays, inserting between
successive pivots the unique frame they determine. Each polygon
has length at least five. A triangle would repeat the same frame
and a quadrangle would give two common perpendiculars. We may
take each polygon to be **induced**, by choosing the shortest
incidence cycle supported on a subset of its pivot rays. Indeed
a chord would give a shorter such cycle. If its frame is already
on the cycle, go from that frame directly to the third pivot
incident to it and take the shorter resulting cycle. The two
shortened polygons still have disjoint frame sets, since a
common frame would contain two distinct pivots from each.

## 3. Choosing the arcs

Each pivot joins distinct frames on its circle of length 90°.
The two arcs yield the two matchings fixing that pivot. Pick
any matching at every pivot, for instance the shorter one with
arbitrary prescribed tie choices. Fix an edge frame F between
two consecutive pivots x and y. Switching the incoming arc
changes the return map at F by a transposition s fixing x.
Switching the outgoing one changes it on the other side by a
transposition t fixing y. Thus for an initial return h the four
possibilities are

    h,    s h,    h t,    s h t,        s ≠ t.

If h is a three-cycle, do nothing. If it is the identity, switch
both arcs to obtain st. If it is a transposition, at least one of
s and t differs from it, so switching just that arc suffices.
Starting from the identity no single switch can work, by parity.

This proves the two-exception assertion. Different pivots have
circles meeting only at the frame of their perpendicularity, if
any. On an induced polygon nonconsecutive pivots therefore give
disjoint circles and consecutive pivots intersect just where
they change over. Each lifted path is simple. The two polygons
use no common pivot, so no arcs can be shared. The argument does
not forbid crossing the other path at the frame of a perpendicular
pair with one pivot on each polygon.

## 4. How many lifts are there?

On a polygon of m pivots the number of choices of arcs inducing
a three-cycle is exactly

    (2^m − (−1)^m) / 3.

Indeed the two maps in the moving slot order of
[060c](060c-cycling-pentagons.md) are a fixed transposition A
and a fixed three-cycle B. Let P,Q be their permutation matrices.
The sum of traces over all words of length m is tr((P+Q)^m).
Up to relabelling P+Q has eigenvalues 2, −1, 0, as follows also
from its row sums, trace one and two identical rows or columns.
Hence the trace sum is 2^m + (−1)^m. Half the words are odd,
with trace one, and the even words have trace three or zero.
Solving gives the formula.

Thus even with the two underlying polygons fixed there are at
least **11 × 11 = 121** pairs of cycling lifts, when all arc
choices are allowed. The count refers to arc choices on labelled
polygons and gives no extra independent charge against the number
of rays.
