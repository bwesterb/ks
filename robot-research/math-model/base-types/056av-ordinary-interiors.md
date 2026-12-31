# Which ordinary rays avoid an entirely ordinary basis

Take an uncolourable family of at most thirty distinct
real rays with exactly twelve geometric bases. Impose every
perpendicular pair and every geometric basis. Assume the
system is flat, meaning that every ray belongs to at most
two bases. A private ray occurs once, an ordinary ray twice.

**Theorem, computer-assisted.** For every basis of three
ordinary rays there must be **another ordinary ray
nonorthogonal to all three**. Through order 29 there
must be **at least three** such ordinary rays.

At order 29 this excludes
[flat12 lines 12 and 14](../flat-data/flat12.txt#L12).
In each, the first basis consists of three ordinary rays
and every other ordinary ray has a mate there. More generally
in the graph joining bases that share a ray, delete a vertex
of degree three and its three neighbours. **An edge must
remain.** Indeed the two bases containing the ordinary ray
from the theorem are both disjoint from the chosen basis.

Through order 29 **at least three edges remain**. This excludes
20 of the [53 incidence patterns](../flat-data/flat12.txt)
on 29 covered rays. The table gives the minimum number of
remaining edges, over choices of the original degree-three
vertex. An edge here may come from an ordinary ray with an
extra perpendicularity to the chosen basis, so the count is
an upper bound on the number of ordinary interiors.

| Remaining edges | Lines |
|---:|:---|
| 0 | 12, 14 |
| 1 | 1, 3, 9, 10, 11, 13, 20 |
| 2 | 2, 4, 7, 15, 18, 19, 27, 28, 29, 34, 42 |

With 29 or 30 covered rays the first bound alone removes two
tree shapes each. If no edge
remains, every further edge is from one of the three neighbours
to a new vertex. A triangle forbids joining two neighbours,
and a square forbids two of them using the same new vertex.
The three branch sizes counting these edges are (2,2,0) or
(2,1,1) at order 29, and (2,1,0) or (1,1,1) at order 30.
All other vertices of the basis graph are isolated.

## 1. The frame

Pass to a ray-critical subset. Every basis is retained by
[056x](056x-twelve-through-thirty.md), since there must be
at least twelve. Thus every ordinary ray is retained and stays
ordinary. In the subset all rays are private or ordinary.

Use the projection search of
[056n](056n-two-threefold-rays.md) and
[056v](056v-two-nonorthogonal-high-stars.md) in the frame
of the proposed basis B. In each coordinate plane Hᵢ normal
to axis i there is one perpendicular pair of non-axis rays
in a basis with i. The remaining eight bases each consist
of three interiors, rays with no zero coordinate, or one plane
normal and two interiors, a side. For the latter the label i
is the plane of the normal.

Denote the side counts by sᵢ, their sum by s and the number
of unpaired plane normals by a. For order N let p count the
ordinary interiors. We have

    0 ≤ sᵢ ≤ 2,      n = 24−s−p,       N = 9+a+n,
    p = 33−N−(s−a),

where n counts distinct interiors. The first bound follows
from [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
since 8−sᵢ bases are untouched at axis i. All other equations
count rays and occurrences. Since s ≤ 6 this gives p ≥ 27−N.
A counterexample would have p = 0 and N ≥ 27, p = 1 and
26 ≤ N ≤ 29, or p = 2 and 25 ≤ N ≤ 29.

## 2. Forms and geometric tests

Use [056ad §2](056ad-three-ordinary-mates.md) with one
existing pair per plane. A side can use either a member of
its plane's pair or an unpaired normal. As before its octant
word gives the sign. No member of a pair can occur on two
sides. An unpaired normal may occur on one or two, with one
common sign. Use all changes of axis signs and all permutations
of the three axes. For the interior identifications use the
same maps that give a least image of the words, carrying along
the repeated normals. Two sides using opposite members of
one pair have different words, as required by their signs.

Keep the common-octant test of 056n and Rule B. In particular
if any sᵢ vanishes, all four interior words are compulsory.
Check the variation of the four weights in the projection
group of the other two axes as in 056ad. For a side on an
unpaired normal in Hᵢ, each ordinary interior in that side
uses one of the 4−sᵢ allowed occurrences for the normal's
group. Count over both sides together if it is repeated.

Start with all pairs of the twelve bases and all contacts with
the axes. Use the extra pair search of 056v §6 with its
restrictions specific to threefold rays inactive throughout.

* Use the projection weights, square and triangle exclusions
  and signed logarithmic orders of 056n §§3–4. A new pair can
  only join two interiors in different octants or an interior
  and a normal of matching sign.
* At v let k(v) count bases containing a neighbour but missing v.
  Use k(v) ≤ 6−r(v) from 057zh, and k(v)+k(w) ≤ 8 on extra
  pairs by 056n §4. Use the private and ordinary extra degree
  requirements of 056v §1.
* Check Rule B on every basis as in 056v §4, and require
  the sum of perpendicular degrees on each basis to be at most
  N−12 by [047f](../interior/047f-fourteen-interiors.md).

## 3. Blocking the selections

As in 056n, list all independent transversals of the initial
graph. Each gives a row of possible extra pairs that must be
hit. Include the extra degree requirements as rows too. Use
[row_priority.py](row_priority.py) to break ties. At each step
prune impossible edges and branch on the first chosen edge of
a still unhit row.

To find short rows the [driver](ordinary_frame.py) transposes
this incidence matrix into blocks of 512 rows. For each edge
store the bit set of rows containing it. Maintain the unhit
rows by deleting these sets after the corresponding edges are
added. For each block compute a,b,c,d, the masks of rows
with at least one, two, three and four possible edges. Start
empty and process each open edge with mask q by

    d ← d ∪ (q ∩ c)
    c ← c ∪ (q ∩ b)
    b ← b ∪ (q ∩ a)
    a ← a ∪ q.

An unhit row outside a gives a contradiction. Inspect the
unhit rows outside d explicitly. As in 056v, any remaining
pair incompatible with all alternatives of such a row is
impossible. These deletions can shorten other rows, so this
test need not always find a shortest row. If it finds no row,
inspect all unhit rows. Recheck availability in the chosen
row before branching. Thus no constraint can be lost when
reaching an unresolved leaf.

## 4. Verification

Run `python3 -B ordinary_frame.py 0` here with assertions
and a C++20 compiler supporting the GNU vector extension.
The argument is p and an optional second argument selects
one order. For the two smaller orders also run
`python3 -B ordinary_frame.py 0 27` and
`python3 -B ordinary_frame.py 0 28`. For p = 1 use
`python3 -B ordinary_frame.py 1 N` with N from 26 through 29.
For p = 2 use `python3 -B ordinary_frame.py 2 N` with N from
25 through 29.

| Order | p | Initial forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|---:|
| 27 | 0 | 2 | 13,365 | 0 |
| 28 | 0 | 9 | 487,302 | 0 |
| 29 | 0 | 25 | 7,831,252 | 0 |
| 30 | 0 | 72 | 238,875,761 | 0 |
| 26 | 1 | 16 | 3,508 | 0 |
| 27 | 1 | 134 | 174,868 | 0 |
| 28 | 1 | 557 | 4,123,112 | 0 |
| 29 | 1 | 1,628 | 100,083,839 | 0 |
| 25 | 2 | 152 | 2,724 | 0 |
| 26 | 2 | 1,449 | 103,770 | 0 |
| 27 | 2 | 6,730 | 2,228,541 | 0 |
| 28 | 2 | 20,698 | 40,593,360 | 0 |
| 29 | 2 | 38,088 | 466,754,039 | 0 |
