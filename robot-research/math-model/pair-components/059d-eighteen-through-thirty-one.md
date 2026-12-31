# Eighteen outside rays even at order 31

**Theorem, computer-assisted.** Let X be a ray-critical uncolourable
system of at most 31 real rays in three dimensions. Use all
perpendicularities and all geometric bases. Take any subset meeting
every basis and repeatedly include the common perpendicular of two
known rays whenever it belongs to X. Either all rays are recovered,
or the remaining rays form **one connected component of at least
eighteen rays**.

In particular any fourteen rays meeting all bases at order 31
generate the whole system. During a motion with prescribed right
angles, work in any moving frame and call a ray fixed if its
coordinates as a direction are constant in that frame. If the
fixed rays meet all bases and there is relative motion, at least
eighteen rays must move. The same conclusion holds for the number
of nonzero velocities in a first-order motion under the same
hypothesis, since a ray with two stationary neighbours must be
stationary.

## The two sides

Let R be the set recovered and G the induced outside graph. By
[051s](../connectivity/051s-at-most-one-zero.md), if nonempty G
is connected and has at least seven matched pairs. Each pair is
a basis with its normal in R, and the links to the normal are
the only edges into R for the two members. G has no triangles
or four-cycles and minimum degree at least two.

For seven or eight pairs, R has at most 17 or 15 rays respectively.
Every ray in R is selectable in a colouring of R by
[051e](../connectivity/051e-integer-forced-zero.md). Thus the
independence number of G is at most the number of pairs minus
two. Otherwise select the normal of the one pair that might
be missing, and use the necessary part of the independent set.
The triangle-covered part H of R has at least four or three
bases respectively by [036](../frame-average/036-ten-bases-always-colour.md).

These are exactly the inputs used in the proofs of
[059](059-seven-pairs.md) and [059b](059b-eight-pairs.md), with
one more available vertex in R. The additional step for seven
pairs is below. No lower bound on the number of rays is needed.

## Seven pairs

Use the fifteen relations on terminals of 059 §2, identifying
a terminal with a distinct normal. Run the tests on candidate
neighbourhoods of 059 §3 with room for 17 rays. Of 5,783,223
triangle-covered graphs through order 17, these are the numbers
passing at least one relation.

| Order of H | ≤ 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|
| Graphs | 0 | 3 | 22 | 177 | 618 | 1,247 |

The sign equations on H as in 059 §3 exclude 2,066 of these
2,067 graphs. The last H has order 15. Its adjacency masks in
order starting at bit zero are

    286 1125 4099 10257 9 8770 34 7936 641 416 2178 1160 24708 20520 12288

Now use the full joining procedure of 059b §§2–4 on this H.
There are three outside graphs and 45 matchings. The 61
partitions of the pairs passing the tests include repetitions
up to symmetry. As in 059b the required nonperpendicular pairs
with disjoint records have at least three edges and at least
four nonisolated vertices. This is checked before use.

There are 338 choices of H with the preliminary neighbourhoods,
then 48 placements, yielding 48 candidates, all of order 31.
All fail the two-term sign equations on the full graph.

## Eight pairs

Apply 059b §§2–4 directly to the 63,061 triangle-covered graphs
through order 15. The outside data are unchanged, with 2,694
graphs, 52,525 matchings and 112,102 partitions. Of the 63,037
possible H after the initial tests, the partial extensions give
174,256 supports and 9,179,051 placements. Again the full sign
equations exclude every candidate, with multiplicity as follows.

| Order | 28 | 29 | 30 | 31 | Total |
|---|---:|---:|---:|---:|---:|
| Sign exclusions | 12 | 4,225 | 93,830 | 7,225,602 | 7,323,669 |

## Check

Run `python3 -B through31.py` here with a C++20 compiler and
assertions enabled. [The driver](through31.py) regenerates both
families of graphs and checks the counts including the unique H.
[terminals.cpp](terminals.cpp) runs the seven-pair preliminary
test. [eight.cpp](eight.cpp) handles both final joins with
`KS_ORDER31` defined and uses `KS_SEVEN` for the first one.
