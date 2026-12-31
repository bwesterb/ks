# Eliminating the five-basis path with three separate pairs

**Theorem, computer-assisted.** Take 29 distinct real rays in
dimension three covered by exactly twelve geometric bases. Join
two bases if they meet. Suppose this graph is the disjoint union
of a path on five vertices, three independent edges, and one
isolated vertex. There is a KS colouring, with all geometric
perpendicularities and bases imposed.

This is [flat12 line 33](../flat-data/flat12.txt#L33). It is one
of the two outstanding flat timeout patterns at twelve bases in
[032c](../flat-cost/032c-inside-the-slow-patterns.md). Ring5
calls it 327, the cover31 list 328. The result covers the whole
pattern, including all choices of the other perpendicular pairs.
Additional bases on the same rays would change the hypothesis.

The point of using the middle of the path as a frame is that its
two ordinary axes already have two ordinary mates apiece.
This fixes which plane normals can be shared. After normalising
the two end bases, choosing the remaining three pairs amounts to
taking a multiset of three small objects.

## 1. The middle basis and its neighbours

Assume uncolourability. Write the path as

    A — U — F — V — B.

A ray shared by three bases would give a triangle, so the seven
shared rays are ordinary, occurring twice. The other 22 rays are
private, occurring once. Take F as the coordinate axes x,y,z
in this order, with x shared by U, y by V and z private.
In the plane H₁ normal to x there is one pair from U. Likewise
in H₂ there is one pair from V. No other perpendicular pair
of non-axis rays lies in any coordinate plane, since it would
give another basis on the corresponding axis.

The nine bases disjoint from F are either interior triples
(all three coordinates nonzero on each ray), or sides with one
normal in Hᵢ and two interiors. Indeed non-axis rays in different
planes cannot be perpendicular. Let sᵢ count sides of label i.
Use the word of a basis to mean the set of projective octants
of its interiors, with 0 for equal signs and i for the exceptional
sign at i. No interior octant can repeat in one basis. At a side
the two projections to Hᵢ have the same line and the two octants
differ by flipping coordinate i, so its word is {0,i} or the
complement. The word also specifies the signs of the normal.

We have **1 ≤ sᵢ ≤ 3**. For the upper bound there are 9−sᵢ
bases untouched at axis i. Use [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
The two end bases A and B use one of the old pair members
at H₁ and H₂ respectively. Each of these is the only further
use of either pair by the shape of the path. At z there
must be an extra neighbour, since the system is ray-critical
by [066f](../flat-cycles/066f-three-interior-edges.md) and z is
private. Its basis cannot be U or V by uniqueness of the common
perpendicular to two axes.

Call any normal outside the two old pairs free. A free normal
in H₁ or H₂ is **private**. Otherwise it forms an extra pair
with x or y, both of which already have two ordinary mates.
This contradicts [066i](../flat-cycles/066i-ordinary-extra-matching.md).
A free normal in H₃ may still be shared.

## 2. A direct count of starting forms

Use the following repair test for each octant u and plane Hᵢ.
Some interior triple or side in Hᵢ must omit u from its word.
Otherwise select the interiors of octant u and the non-axis
normals in its closure. This is independent and hits every
side and each of U,V. On a side the normal is in the closure
exactly when the word omits u. All interior triples are hit by
assumption. Drop the selected neighbours of axis i and add
that axis. No disjoint basis loses its selection, by the test.
Any basis through the axis is now hit. This would colour
the system. The test implies Rule B used in
[056v §4](../base-types/056v-two-nonorthogonal-high-stars.md).
For instance two planes with just one normal each require at
least three interior triples, since their two words together
use three different octants.

The words of A and B intersect in one octant. Change axis signs
to take that octant to 0. Now their words are 01 and 02. Use
the ten possible words

    012, 013, 023, 123, 01, 23, 02, 13, 03, 12.

Choose a word for the isolated basis. For each of the three
remaining two-base components take an unordered pair of words
and specify their shared ray as follows.

* It may be an interior, in any octant common to the two words.
  This is impossible for two sides in the same plane. For distinct
  normals their common perpendicular is the axis itself. With
  the same normal it would repeat the basis.
* It may be a normal in H₃. Then both words must be 03 or both
  must be 12.

Take a multiset of three of these choices. Retain the side
counts and the repair test. Identify the two choices of order
of x,y. This gives **42,809** forms. The optional
[direct check](five.py) does precisely this and compares the
entire set of forms with the input to the next step.

## 3. Excluding the forms

Use the generation and verification in [085e §§2–3](../three-poles/085e-two-different-failures.md),
here with nine bases away from the frame and its two neighbours.
In each plane with an old pair, there is one marked side using
one member of the pair, as specified by its word. If f free
normals are repeated in H₃ there are 3−f shared interiors.
On the nine bases keep a matching of three edges with the two
marked sides isolated. All free-normal groups satisfy the bound
of 085e with 5−sᵢ in place of 7−sᵢ. Indeed each of the other
seven bases shares at most one ray with another of the nine,
and 5−sᵢ ≥ 2. Thus the group bound cannot remove a direct form.

Start with all pairs in bases and the contacts of all free
normals with the corresponding axes. Each independent selection
hitting every basis in this graph requires an extra pair between
two selected rays. The search imposes these obligations together
with the minimum extra degrees and tests possible pairs as in
[056av §§2–3](../base-types/056av-ordinary-interiors.md).
Use the signed logarithmic orders, the plane group tests, Rule B,
the basis degree sums, the minimum of two extra neighbours at
ordinary rays with no ordinary mates, and 066i whenever two
ordinary rays form an extra pair. This last result suffices.
We do not assume there are no such pairs.

Run in this directory with assertions enabled and a C++20
compiler supporting 128-bit unsigned integers and GNU vectors.

    python3 -B ../flat-cycles/rooted.py 33 --emit | python3 -B five.py
    python3 -B ../flat-cycles/rooted.py 33

The [driver](../flat-cycles/rooted.py) and
[generator](../flat-cycles/rooted.cpp) give exactly the direct
forms, once each, including side signs and identifications.
The search used 204,700,788 rows in 93,775,472 nodes and
reached **zero unresolved leaves**. This rules out the
assumption of uncolourability.
