# A two-vertex cut would have one of two explicit sides

**Theorem, computer-assisted.** Suppose G is the full perpendicularity
graph of a ray-critical real KS system on n ≤ 31 rays. If removing
p and q disconnects G, write the two sides with p and q restored
as A and B. Up to exchanging sides and terminals the following
are the only possibilities.

| Type of p,q in A | Type in B | Rays in B | Required n | Absolute overlap |
|:---|:---|---:|:---|:---|
| {11} | {00,01,10} | 8 | ≥ 29 | at most 1/3 |
| {10} | {00,01,11} | 10 | 31 | at least √8/3 |

In particular p and q must be nonorthogonal. In each row the marked
graph on the small side B is unique. The cut produces exactly two
components. This proof uses neither the computer search reported
in [round 5](../../notebook/05-more-left-field.md) nor any pending
order-18 computations. The stronger 3-vertex-connectivity conclusion
through order 30 in that round relies on searching the large side
as well. The present theorem leaves that side open.

## 1. The large side forces a one

Start with any partition of the components of G−{p,q} into two
nonempty groups. All bases and edges of G lie in the two restored
sides. Both are colourable by criticality. Their types on p,q must
be disjoint. At least one type forbids 00, say the one on A, and
so [051c](../connectivity/051c-sharp-two-zeros.md) gives

    |A| ≥ 20,      |B| = n + 2 − |A| ≤ 13.

On B neither terminal is forced zero by
[051e](../connectivity/051e-integer-forced-zero.md). If p,q were
perpendicular, B would therefore allow both 10 and 01, covering
every possibility on A.

Suppose A forces neither terminal to one. It must allow both 10
and 01, so B forces equality. It must allow 11. Both terminals
are in bases of B, since otherwise one could give an uncovered
terminal zero in a colouring realising 11. Every other vertex
is covered by a base in B by criticality in G. The small test of
[054 §3](054-three-terminal-costs.md) finds no equal pair through
fourteen vertices in a triangle-covered square-free graph.
Concretely, the columns of the matrix of all colourings are
pairwise distinct. This is checked even without geometry and
includes disconnected graphs.

Hence A forces p to one. By
[037b](../prescribed/037b-forced-one.md),

    |A| ≥ 23,      |B| ≤ 10.

B must allow p to be one, so A cannot allow both 10 and 11. Thus
A has one of the two singleton types in the table.

## 2. Identifying B

All internal vertices of B have degree at least three, since each
has the same degree in G. Both terminals have degree at least two
in B. For a terminal of degree at most one which is to receive
zero, delete it and restore it at zero. The other terminal can
receive one by 051e. If a degree-at-most-one terminal is to
receive one, prescribe its single neighbour zero when present.
With the other terminal zero use 051c. With the other terminal
one this is a single 10 prescription on at most nine rays, which
is possible by [051 §3](../connectivity/051-cuts-and-types.md).
Nonorthogonality ensures that the neighbour is not the other
terminal. These extensions would make the forbidden pattern possible.

Use [boundary.py](boundary.py), function `pair_test`. The square-free
graphs of minimum degree two at orders 3 through 10, including
disconnected ones, number

    1, 0, 2, 4, 10, 30, 116, 546.

Try every possible marking with every other degree at least three.

* If the forbidden pattern is 11, require that deleting any other
  vertex permits 11. This follows by criticality since A still
  forces 11. Exactly one marked candidate remains. It has terminals
  0,1, bases (2,5,7), (3,4,6), and extra pairs
  0–6, 0–7, 1–4, 1–5, 2–3. This is the eight-ray Clifton gadget.
* For forbidden 10 exactly one ordered marking remains. It has
  (p,q) = (1,0), bases (0,8,9), (2,5,7), (3,4,6), and extra pairs
  1–6, 1–7, 1–8, 2–9, 3–9, 4–5. This needs ten vertices, so
  |A| = 23 and n = 31.

Both have precisely the stated types by direct inspection or the
exact coordinates in [examples.py](examples.py). In both, deleting
the two marked vertices leaves the graph connected. If G−{p,q}
had at least three components, each with the terminals would be either the large side
or one of the listed small sides. Two large components are impossible.
Two small components together with p,q cannot be a large side, since
even two ten-vertex sides give only eighteen vertices together.
Nor can they be a listed small side, by connectedness after deleting
p,q. Thus exactly two components occur.

## 3. Geometry

The first overlap bound is the
[Clifton inequality](../yu-oh/016-virtual-cliques.md). In the
ten-ray graph there is a Clifton gadget on terminals 1 and 9,
with outputs 4 and 5. Thus |1·9| ≤ 1/3 for unit representatives,
where numbers denote the rays. The base (0,8,9) and the edge 1–8
then give |1·0|² = 1−|1·9|² ≥ 8/9. Both bounds are attained for
the small sides themselves.

The term “type” here refers to extendible strings, independently
of terminal degrees in the small graph. In particular the terminals
of the eight-ray gadget belong to no base in B. Requiring all vertices
of a side to be covered would miss precisely this possibility.
