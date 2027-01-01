# Movable holes from one joint average

Use the full graph of n distinct real rays in dimension three,
covered by geometric bases. Assume flatness, so every ray belongs
to one or two of them. A KS colouring is an independent selection
meeting each basis. A proper labelling uses three labels, with
perpendicular rays different. Write m for the number of perpendicular
pairs.

**Theorem, using the constants of [062c](../frame-cover/062c-three-neighbours.md)
and [062e](../frame-cover/062e-prescribing-a-hole.md).** In a flat
uncolourable system one can obtain two proper labellings off two
holes by moving just one hole along an edge, provided

* n = 29 and m ≤ 62, or
* n = 30 and m ≤ 61.

The two labellings use the **same reference frame**. In the move,
give the old hole the label of the new hole and leave every other
label unchanged. With n = 29 the conclusion still holds at m = 63
if at least two vertices have degree three.

For m ≤ 59, without any restriction on n, there are even **four**
labellings from one frame. Their hole pairs consist of choosing one
endpoint from each of two disjoint edges. At least one edge has both
ends shared, meaning in two bases. Both moves are available from
every corner of this rectangle.

These are restrictions on an uncolourable family. They do not prove
that a move reaches a KS colouring. The count of 72 pairs at 29
leaves a range above the first threshold.

## 1. Two statistics in the same frame

In a generic random frame give each ray the index of the largest
absolute coordinate. A conflict is a perpendicular pair with
equal indices. Count the conflicts by C. Use the score of
[107 §1](107-two-orders-on-each-class.md) to choose which rays
to erase. Write H for this number, counted before any restorations.
On **every** frame,

    C ≥ H ≥ 2.

Indeed each erased ray can charge a different edge, pointing to a
neighbour of lower score. The lower bound on H follows from flatness
and uncolourability. Every erased incidence costs one missing label
at a basis, and all three labels have to be missing somewhere.

With

    q = 0.05018771,
    a = 0.048044674420,     b = 0.054845757597,
    B(n,m) = 2na + (2m−4n)(b−a),

the cited estimates give E C ≤ m q and E H ≤ B(n,m). No independence
is used. The conflict expectation holds for any number of rays.

If E(C+H) < 6, choose a frame with C+H ≤ 5. This forces H = 2 and
C ≤ 3 simultaneously. At (29,62) the upper bound is 5.952637801776
and at (30,61) it is 5.957732941554. At (29,63) the excess above six
is 0.016427678130. For every degree-three ray replace its allowance
3a−b in B by 3q/2. Indeed the two ends of each conflict are equally
likely to be erased on account of that edge. Two such savings exceed
the excess.

## 2. Reading a move off the conflict graph

Any two vertices meeting all conflict edges give a proper labelling
after their removal. Every such pair is admissible in the **same**
dominance frame. A single vertex meeting all conflicts is impossible
by flatness, since at most two missing labels would result.

With C = 2 the edges must therefore be disjoint. Choosing each of the
four pairs of endpoints gives the rectangle. If both edges had a
private endpoint, erasing those two would give the same contradiction.
For m ≤ 59, E C < 3 already forces this case.

With C = 3 a triangle of conflicts is impossible. In an orthonormal
triple of unit vectors sharing a largest index, the three squares in
that coordinate would all exceed 1/3. A star would have a one-vertex
cover. Three disjoint edges are excluded by H = 2. This leaves

* a path of three edges, or
* a two-edge star and a separate edge.

In either case there are two covers of size two differing by a move
along an edge. On the path 1–2–3–4 take {2,3} and {2,4}. In the
second case keep the centre and move along the separate edge.
If the fixed hole is private then the two exchanged endpoints are
both shared.

The hole move of [049zzp](../fields/049zzp-two-omitted-rays.md)
uses properties of the labels on the wings of an ordinary hole.
Here the movable hole can itself be private. Retaining a common
frame allows the order and sign tests on **every** cover.

## 3. Several different conflict sets must be available

Let ℱ consist of possible conflict edge sets with two or three edges
that admit a two-vertex cover. One may use any superset of the
geometrically possible sets. For example, take any abstract
labelling of all the rays and form its conflicts. Keep a set only
when every two-vertex cover of it gives a labelling passing a
necessary geometric test.

Give perpendicular pairs nonnegative weights w(e) with

    Σ_{e in K} w(e) ≥ 4−|K|      for every K in ℱ.

Then

    q Σ_e w(e) ≥ 6 − B(n,m) − m q.                              (1)

Indeed if C+H < 6, the actual conflicts form a member K of ℱ and
their weights supply the deficit 6−C−H. Take expectations. In
particular, writing N₂ and N₃ for the numbers of distinct surviving
conflict edge sets of size two and three, choose one edge of each
set and give it weight 4−|K|, adding weights on coincidences.
The following are lower bounds on 2N₂ + N₃.

| n | m = 58 | 59 | 60 | 61 | 62 |
|---:|---:|---:|---:|---:|---:|
| 29 | 7 | 5 | 4 | 3 | 1 |
| 30 | 5 | 4 | 3 | 1 | — |

The weights can do more when sets intersect. On 29 rays with
61 pairs, the right side is 0.111152074578 > 2q. Thus there cannot
be a single edge belonging to every surviving conflict set of
sizes two and three. If N₂ = 0, even **two** edges cannot meet all
such sets.

[107c](107c-three-blocks-at-a-hole.md) applies (1) after testing
signs only on the labelled subgraph and on the neighbours of
individual holes. [blocks.py](blocks.py) checks the arithmetic in
trillionths.

## 4. A parameter for more conflicts

For any real λ ≥ 0 replace C+H by C+λH. If H ≥ 3 then its value is
at least 3+3λ. Otherwise H = 2, and the possible deficit is
3+λ−C. Thus one may require

    Σ_{e in K} w(e) ≥ 3+λ−|K|

on all possible conflict sets admitting a two-vertex cover with
|K| < 3+λ. The resulting bound is

    q Σ_e w(e) ≥ 3 − m q + λ (3−B(n,m)).

For example, at (29,64) use λ = 2. The right hand side is
0.051578331032, larger than q. This version needs the
four-conflict cases as well. At 29 the bound on H stays below
three all the way through 72 pairs. For large λ the test then
largely reduces to asking for any two-hole labelling.
