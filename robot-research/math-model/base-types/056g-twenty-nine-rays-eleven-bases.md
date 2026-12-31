# Eleven bases on twenty-nine rays cannot have a basis of shared rays

**Theorem, computer-assisted.** Suppose twenty-nine distinct real
rays in dimension three are covered by precisely eleven orthogonal
triples. Require every geometric triple and every perpendicular
pair. In an uncolourable system, **each basis contains a private
ray**. Deleting any basis therefore leaves at least eight bases.

This excludes lines 1 and 2 of
[flat11.txt](../flat-data/flat11.txt). Together with
[056f](056f-thirty-rays-eleven-bases.md) the surviving incidence
possibilities on 29 or 30 covered rays are particularly simple.
Make a graph on the repeated rays by joining two that occur together
in a basis. Every repeated ray occurs twice by
[027c](../zero-arcs/027c-nine-required.md), so this graph has
maximum degree two. It has at most four vertices. There is no
triangle since every geometric triple is listed and must have a
private ray, and no four-cycle since any two rays have at most
one common perpendicular. Thus the graph is a **disjoint union
of paths**, including isolated vertices.

## 1. One extra repeated ray

Suppose the three axes of B all occur twice. Keep all notation
from 056f. The three further bases meeting B are
Dᵢ = {axis i, pᵢ, qᵢ}. Again each label i occurs on one or two
side bases among the seven bases avoiding B. The sign test gives
the same seven forms. These steps in 056f use neither disjointness
of the seven bases nor a count of the distinct interiors.

There are now four repeated rays, since 33−29 = 4. Besides the
three axes there is exactly one, denoted d. Here are all cases.

* **Interior.** Identify two interior occurrences in the same
  octant. Two sides with the same label cannot share an interior,
  since its unique normal in that plane would also be common and
  hence the bases would coincide.
* **Two sides.** The same plane ray is the normal of two sides.
  They have the same label and the same sign, since all their
  endpoint projections are parallel in that plane. Thus the words
  coincide. Only form 3 has this possibility.
* **Wing.** A side normal is also a member of Dᵢ for the matching
  plane i. Call that member pᵢ and mark the corresponding side.

The plane cases exhaust the remaining options since a non-axis
plane ray lies in only one coordinate plane. In particular two
different wings cannot share d. The following counts are up to
the word symmetries of 056.

| Form from 056f | Interior | Two sides | Wing |
|---:|---:|---:|---:|
| 1 | 5 | 0 | 2 |
| 2 | 8 | 0 | 2 |
| 3 | 12 | 1 | 2 |
| 4 | 16 | 0 | 3 |
| 5 | 14 | 0 | 2 |
| 6 | 7 | 0 | 1 |
| 7 | 8 | 0 | 1 |

The program identifies two equal letters in two words, or marks
a side, only if this choice is lexicographically least under all
octant permutations and compatible word permutations. In form 3
it also tries identifying the normals of the identical words.

## 2. Required contacts

In each plane Hᵢ there is exactly one pair pᵢ,qᵢ. A side normal
outside that pair is called unpaired. The following two conditions
of 056f still apply.

1. An unpaired normal must have an interior neighbour beyond all
   its own side endpoints.
2. Each pᵢ and qᵢ has an interior neighbour.

For a plane ray occurring just once use 056f §1 unchanged. If
d = pᵢ, its side already provides two neighbours. If d is an
unpaired normal common to two sides, suppose it has no further
neighbour among the interiors. Prescribe axis a ≠ i at one,
meeting B and Dₐ. Omit both sides. By 027c one can meet the other
seven bases with that prescription. Erase any selected endpoints
of the two omitted sides, all private. Select d since axis i is
zero and all its other neighbours are now zero. This would give
a colouring.

A pair of residual bases sharing d admits no additional contact
between their exclusive rays, since two perpendicular exclusive
rays would identify the two bases in d's plane. Mark this pair
as unavailable at the start. For an additional interior
perpendicularity charge all pairs of residual bases containing its
ends. For an additional interior neighbour of a side normal charge
all pairs containing that side normal and that interior, respectively.
The charge applies in particular to both sides when they share d.
No pair of residual bases can be charged twice, by 056f §3. In
the wing case a neighbour of qᵢ does not cost a contact with the
marked side, since only pᵢ belongs to that side.

## 3. Multiplicities in the projection test

For plane i use the uᵢ = 7−sᵢ untouched bases of axis i. In the
projection groups of 056f §3 start with one unit of weight per
interior occurrence in the seven residual bases. Subtract one
occurrence for every endpoint of a side of label i, including
the marked side in the wing case. This gives d weight two if
it is an interior in two untouched bases. Thus the bounds in 056f apply to the weighted counts.
A group known to include the endpoints of the marked side
necessarily belongs to the unique paired group. For two sides
sharing their normal impose a common group on all four endpoints
before searching.

Here is an extra test if d is an interior and sᵢ = 2. There are
only five untouched bases.

* If d belongs to a side of label i, its other occurrence is in
  an untouched base. The unpaired normal of that side then already
  meets its allowance of uᵢ−4 = 1. A further neighbour as required
  by §2 would occur in another untouched base. Indeed the competing
  side of label i has a different normal and its endpoints cannot
  be neighbours of this normal. This is impossible.
* Otherwise d occurs in two untouched bases. By
  [051l §3](../connectivity/051l-quadrant-switches.md) its group
  must be paired and have the four weights (2,1,1,1). It meets
  each of the three remaining untouched bases in a direction
  different from that of d. Such a ray x is necessarily interior.
  A non-axis plane ray from another plane projects to a coordinate
  axis in Hᵢ, while neither of the two perpendicular lines for d
  is a coordinate axis. Each x therefore lies in a different
  octant from d. Add one row per remaining untouched base
  requiring Rᵢ(d,x) for one such x.

All other rows and signed log comparisons are as in 056f. For
forms 5–7 the symmetry rule of 056f §4 uses only permutations
preserving the chosen identification or marked side, and requires
a witness only for each unpaired normal.

## 4. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B star29.py

[star29.py](star29.py) produces the 84 instances in §1. It uses
the build in [star.py](star.py) with the two modified headers
[star29.hpp](star29.hpp) and [star29_search.hpp](star29_search.hpp).
These count occurrences, mark contacts and impose the extra rows
described above. The checker reports counts by the number of
distinct interiors.

The full check took about ten minutes on one CPU.

| Case | Interiors | Forms | Search nodes | Surviving leaves |
|:---|---:|---:|---:|---:|
| Interior | 14 | 5 | 5 | 0 |
| Interior | 15 | 8 | 44 | 0 |
| Interior | 16 | 28 | 7,870 | 0 |
| Interior | 17 | 29 | 9,183,851 | 0 |
| Two sides | 17 | 1 | 129,644 | 0 |
| Wing | 15 | 2 | 267,799 | 0 |
| Wing | 16 | 2 | 319,475 | 0 |
| Wing | 17 | 5 | 3,572,955 | 0 |
| Wing | 18 | 4 | 14,654,865 | 0 |

All 84 instances close, after 28,136,508 nodes in total.
