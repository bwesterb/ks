# No six-cycle of bases at order 30 with twelve bases

**Theorem, computer-assisted.** Suppose 30 distinct real rays in
dimension three are covered by precisely twelve geometric bases.
If six bases form a cycle in the graph joining intersecting bases,
the family admits a KS colouring. All perpendicular pairs and
geometric bases are imposed.

Indeed in an uncolourable family every ray occurs at most twice by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
The 36 slots therefore give just six ordinary rays (multiplicity
two). A six-cycle uses all of them, leaving six isolated bases.
The criticality and the absence of extra pairs between ordinary
rays here follow directly as in
[090 §3](090-three-independent-neighbours.md). In particular no
assumption about extra pairs in other incidence patterns is needed.

## 1. Choose a basis where the side count is largest

Write the cycle in order as

    F — U — A — B — C — V — F.

Use F as coordinate axes x,y,z, with x shared by U, y by V and
z private. Use the terminology and arguments of
[087 §§1–2](../path-frames/087-five-basis-path.md). A side has
one non-axis plane ray and two interiors, while an interior
triple has three interiors. The nine bases disjoint from F are
A,B,C and six isolated bases. For each of the three coordinate
planes there are between one and three sides. Indeed A and C
use a mate in U and V respectively. A neighbour of z outside F
is required by criticality. The upper bound follows from
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
since 9−sᵢ bases avoid the axis i and all its neighbours.

The number s of sides is largest on the cycle for our choice
of F. By [090 §3](090-three-independent-neighbours.md), s ≥ 6.
Exactly two ordinary rays are interior, shared at A,B and B,C.
The total number of interiors is 27−s−2.

Label the four projective octants 0,1,2,3 as in 087, and write
a word for the octants of the interiors in each disjoint basis.
The possible words are

    012, 013, 023, 123, 01, 23, 02, 13, 03, 12.

The octant common to the words of A,C can be taken to 0 by
sign changes, making those words 01 and 02. Their plane rays
are the corresponding members of the old pairs of U,V, fixed
by the signs of their words. The shared interiors have different
octants i ∈ 01, j ∈ 02. The word of B must contain both. A side
on plane 1 or 2 is impossible for B, since sides in one plane
cannot share an interior. Every other plane ray is private.

Take six words as a multiset for the isolated bases. Keep the
side counts and the octant repair condition of 087. For each
axis and each octant, at least one interior triple or side of
that axis must omit that octant. Identify the two orders x,y,
which interchange A and C as well. This gives the entire list.

| s | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Forms | 97 | 258 | 386 | 309 | 173 | 64 | 6 |

## 2. Compare the other five bases at each step

Apply the extra-pair search of [087 §3](../path-frames/087-five-basis-path.md),
forbidding every extra pair between ordinary rays as justified
above. Each independent transversal of the starting graph has
to contain an extra pair. Use the two-extra-neighbour bound of
[089](../ten-bases/089-no-forced-one-on-25.md) for ordinary
rays without ordinary mates, a condition vacuous in this cycle.

All neighbours of the axes are already specified. In this pattern
the sum K of the three k values on F is s+2 by 090. At a different
cycle basis the analogous sum is at most K. Track lower bounds on k
as further perpendicular pairs are inserted. Reject if a sum of
lower bounds exceeds K. For a slot of one of these bases, subtract
the other two lower bounds from K to obtain a new upper bound on
its k. These are valid simultaneously for all five other choices
of F. In the program eligibility is tested by following both arms
of the cycle until they return to their starting vertex.

## 3. Reproduction

Run in this directory with assertions enabled and a C++20
compiler supporting 128-bit unsigned integers and GNU vectors.

    python3 -B cycle6.py

The [direct generator](cycle6.py) gives 552 forms. It uses
[strongest.py](strongest.py) and [equivalent.hpp](equivalent.hpp)
for the maximum comparison. Add `--all` to check all 1,293 forms
without the six-side bound. Add `--emit` to output the starting
forms alone.


    records 552 nodes 35606267 rows 3644423 leaves 0

No unresolved branch remains. A separate generation using the
identifications of [087](../path-frames/087-five-basis-path.md)
agreed on all 1,293 forms after relabelling and also closed
every form without the six-side bound.
