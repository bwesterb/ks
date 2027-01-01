# The unique forced zero through 23 rays with at most ten bases missing it

Impose all perpendicular pairs and all geometric bases on a
finite set of distinct real rays in dimension three. Fix a
member X. Write d for its perpendicular degree, r for its
number of bases, and k for the number of bases *missing* X
that contain a neighbour of X.

**Theorem, computer-assisted.** Suppose **at most ten bases
miss X**.

1. Through 23 rays, failure to select X gives exactly
   [091](091-ten-bases-forcing-zero.md), up to relabelling and
   orthogonal transformations. This has 23 rays, d = k = 4,
   r = 0. In particular its squared cosines generate the
   cubic field in [091b](091b-fields-of-the-marked-system.md).
2. In an uncolourable family on N rays with k ≤ 4,
   **d ≤ N−21**. This applies at every N ≤ 30, since
   [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
   requires six bases to miss X⊥.
3. In an uncolourable family on N rays, the bases away from
   X together cover **at least 23 rays**. In particular
   at least **24+2r−N** of the 2r mates of X occur in a
   second basis. Here there is no restriction on k.

Through order 30 a ray with r = T−10, where T counts all
geometric bases, therefore satisfies

    N ≥ 21+2r,        r ≤ 4,        T ≤ 14.

This removes the fivefold ray at fifteen bases left in
[091i](091i-three-pairs-on-nineteen.md). At fourteen bases
a fourfold ray needs three shared mates on 29 rays, two on
30. On 29 rays it has **no** other perpendicular neighbours.
At thirteen bases a threefold ray on 29 rays needs a shared
mate too.

**Plane version.** Through 22 rays with at most ten geometric
bases, **any three coplanar rays can simultaneously receive
zero**. More strongly, the only failure to give an entire
plane zero is the 22 rays of 091 without X, with the plane
X⊥. Indeed, adjoin the normal if absent. By part 1 the
only obstruction to selecting it is 091. All fifteen nonzero
strings on its four horizontal rays are realised by
[091 §3](091-ten-bases-forcing-zero.md).

## 1. Nineteen active rays

Call the rays perpendicular to X horizontal and the other rays
besides X active. With X selected every horizontal gets zero.
A basis missing X contains at most one horizontal slot since
two determine X. We must hit every active triangle and each
of k pairs whose normals are present as horizontal rays.
All selected rays must be pairwise nonorthogonal.

Suppose k ≤ 4 and there are at most nineteen active rays,
but X cannot be selected. Take a smallest contradictory
active subset retaining the surviving contexts, then thin
the required pairs, then minimise the other active edges,
as in [091c §1](091c-ten-contexts-and-four-pairs.md).
If there are at most eighteen vertices left, the only
possibility is 091 by that theorem. It already consumes
all ten bases away from X, with four different normals.
It allows X at zero even after adding arbitrary horizontal
rays by 091 §4. Any discarded active ray is in no basis
and may be restored at zero.

Otherwise all nineteen vertices are needed. All four pairs
are needed by 091i. There are nine or ten contexts by
[027c](../zero-arcs/027c-nine-required.md). Importantly,
no active triangle and no pair requirement has been lost.
The four retained pairs have four different normals, and
a colouring with X zero always exists. We check these last
two claims in §3. They prove part 2 since N−1−d counts the
active rays.

## 2. Finishing the small case

Suppose X cannot be selected through order 23.
At four or more horizontal rays use
[091g](091g-ten-contexts-through-eighteen.md).
At two or fewer use [091p](091p-two-neighbours-on-twenty-three.md).

At three horizontal rays each of them occurs in a basis away
from X. Otherwise delete an unused one and select X by
[091d](091d-two-zeros-at-ten-bases.md). The deleted ray can
be given zero because every lost basis contains X. If k ≥ 5
apply [091k](091k-three-labels-on-twenty-three.md).
If k ≤ 4 there are at most nineteen active rays, so §1
requires four different normals. This proves part 1.

For part 3, let U be the union of the bases missing X. All
geometric bases in U are among these. If |U| ≤ 22, adjoin
X to U. A selection of X extends to the original family by
giving all further rays zero. By part 1 this leaves only
091. But all remaining horizontal rays extend its colouring
at X zero by 091 §4, and every remaining active ray can be
given zero. Thus |U| ≥ 23. If H of the mates are shared we
have |U| ≤ N−1−2r+H, as claimed.

## 3. Finite checks

Use the generator and geometry tests of 091i with four
pairs instead of three. Group the first survivors by the
full adjacency matrices of 091c §2, then apply the same
squared-cosine interval test at depths 34 and 64. Each pair gets a
formal normal perpendicular to X and its two endpoints.
The interval tests allow coincidence at nonadjacent labels.
Of the first survivors 135 have nine contexts and 138 have
ten. After grouping these counts are 64 and 80, after depth
34 they are 19 and 19. **All nine** survivors at depth 64
have ten contexts.

First, try identifying any two of the four normals. This
requires that the two sets of endpoints have disjoint
active neighbourhoods. A common active neighbour of an
endpoint of each pair would have to be their common
horizontal normal. For each eligible identification merge
the two labels and repeat the interval test. It excludes
all such graphs, even allowing further identifications.

Second, try giving X zero, using the extension check of
[030d](../active-extension/030d-eighteen-active-reduction.md).
For clarity, let S be an active selection meeting every
active triangle. A retained pair missed by S forces its
horizontal normal to one. Each member y of S forces its
unique horizontal neighbour X × y to zero if present.
The only possible conflicts are

* a perpendicular pair in S,
* two perpendicular forced ones among horizontal rays,
* a forced one perpendicular to a member of S,
* two perpendicular forced zeros among horizontal rays.

Without these conflicts, complete each perpendicular
horizontal pair with complementary values and give any
unforced singletons zero. This works since horizontal
perpendicularities form a matching, all their bases
contain X, and the four known pairs give **all** the
basis requirements with one horizontal and two active
rays.

Enumerate active selections meeting all active triangles
and independent for the retained edges. For each selection,
test all its potential conflicts by adding the corresponding
perpendicularity and any necessary formal normals.
For each graph some selection has every one of its possible
conflicts excluded. Thus this selection works in every
placement of that graph.

## 4. Replay

Run [four_nineteen.py](four_nineteen.py) with assertions
and a C++20 compiler. The optional `--log` argument accepts
the complete classifier output for `19 4 4`.

    python3 -B four_nineteen.py

| Stage | Count |
|---|---:|
| Covered bare patterns | 4,142 |
| Search nodes | 5,887,201,307 |
| Geometry inputs | 215,397,500 |
| Passing the first geometry tests | 273 |
| Grouped | 144 |
| After depth 34 | 38 |
| After depth 64 | 9 |
| Eligible identifications | 8 |
| Identifications after depth one | 2 |
| Identifications after depth eight | 0 |
| Direct extension at depth one | 3 |
| Further direct extension at depth eight | 6 |

[091u](091u-two-cubic-obstructions.md) gives an independent
algebraic finish on these nine graphs, including the exact
24-ray example with four distinct normals.
