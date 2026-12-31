# Four forced ones and their incident bases on 24 rays

**Theorem under local hypotheses, computer-assisted.** Use
all geometric bases and perpendicularities on 24 distinct real
rays in dimension three. Assume the system is colourable.
Suppose every ray forced to one
occurs in at least two bases, and every mate of every such
ray has degree at most four. Then **at most three rays are
forced to one**.

Here a mate occurs together with the ray in a basis. Apply
the theorem to the 24-ray group of the exceptional matching
partition of [072c](../rigid-pieces/072c-splitting-rigid-pieces.md).
There must be a forced one occurring just once or with a
mate of degree at least five. Such a mate has degree exactly
five by [037](../prescribed/037-horizontal-choice.md).
The hypotheses concern all forced ones, including any in
addition to the four endpoints of that cut.

## 1. Two hand restrictions at any number of bases

Let F be the set of forced ones in a colourable system,
and P the selected rays in any colouring. For every p in F
there is an incident basis in which **both other slots have
neighbours in P other than p**. Otherwise remove p and
choose one unblocked mate per incident basis. These choices
are mutually compatible, since in the plane perpendicular
to p different mate pairs have no contacts.

Consequently any colouring of a system with four forced
ones selects **at least five** rays. Indeed take unit
representatives. The two neighbours a,b just found are
distinct and satisfy

    a · b = (a · p)(b · p),

since the components along the two mate directions have
zero inner product. Thus p is the right-angle vertex of
the spherical triangle a,p,b. Its opposite edge has
strictly least absolute overlap in this triple.

If there were just four selected rays then all four triples
would have right angles at distinct vertices. Label a,b the
pair of least absolute overlap and c,d the remaining rays.
The triples abc,abd must be right at c,d respectively, so
acd,bcd are right at a,b. Every triple has positive product
of its three inner products, so orient all rays to have
positive pairwise inner products. Then

    ab = ac · bc = ad · bd,      cd = ac · ad = bc · bd,

where juxtaposition denotes inner product. This gives
ac = bd = x and ad = bc = y. In the order a,c,d,b the
Gram matrix is the Kronecker product of two 2 by 2
correlation matrices with off-diagonal entries y and x.
It has positive determinant (1−x²)²(1−y²)², impossible in
dimension three.

A second useful restriction holds on fixing a nonempty
proper subset I of F at one. Erase I and its neighbours
that occur only in bases meeting I. Let Q be its remaining
neighbours, prescribed zero. Every p in F outside I gives
a forbidden all-zero clause on Q together with p. Indeed
any such colouring would extend by restoring I at one
and the other erased rays at zero. Thus Q has size at
least one if at most 23 rays remain, by
[057zzg](057zzg-always-assign-zero-on-23.md). If at most
20 rays remain and there are two further forced ones,
then Q has size at least two, by the unique forbidden
pair of [051f](../connectivity/051f-two-zero-equality.md).

## 2. Start with the forced rays

Suppose now f = |F| ≥ 4 under the hypotheses of the theorem.
For each p in F, deleting any other ray permits p zero by
057zzg. Hence every vertex occurs in a basis and has
degree at least three. In fact for p zero we may ignore
every extra edge at p, meaning a perpendicularity in no
basis. A vertex outside p of degree two after this omission
could be restored from its two mates after deletion.

By [051k](../connectivity/051k-degree-four.md), each forced
one is in either two or three bases. At the threefold rays
each basis has at most one mate occurring again. Let b of
the forced rays be threefold. Start by placing just these
2f+b bases, called the stars. Their other slots are mates
forced to zero, in a set Z. Every mate appears at most
twice. The b threefold rays have at least 3b mates occurring
just once in the stars. Counting the 4f+2b slots gives

    4f+2b ≤ 2|Z|−3b,        6f+5b ≤ 48.

Also any two forced rays have at most one common mate.
Therefore the number of rays still outside F and Z is
at most 24−5f−2b+binomial(f,2), hence at most ten.

Any mate occurring twice in the stars already has degree
four. We can reject the placement if one can meet the stars
using only F and these repeated mates, with some member of
F omitted. Such a change extends to the system, keeping
all values outside the stars. No selected repeated mate
has a further contact and every other basis is unchanged.
For example, when all members of F occur twice, consider
the graph connecting two members if they share a mate in
the stars. A cycle using both bases at every vertex of the
cycle is impossible. Replace those forced ones by the
shared mates on the cycle.

## 3. Generating all candidates

The [checker](four_ones.cpp) uses the relabelling and strict
projection tests of 051k. The strict test only discards a
cycle of strict squared-projection inequalities, without
numerical tolerances.

Build the stars with the threefold rays first. At a new
basis use two fresh mates, or reuse one or two old mates
occurring just once. Respect the restriction at a threefold
ray from 051k. Insert any basis only at pairwise distances
at least four, since a shorter path would repeat an edge
of an existing triangle, give a second completion or make a
square. Allow infinite distance. Vertices of F have loops
in the relabelling key. In each stage their current degrees
distinguish completed stars from a star being built and
the unused centres. The full key identifies only isomorphic
graphs.

After the switch test of §2 add all other bases by the same
distance rule. Each has at most one member of Z. Indeed with
two such members its third slot would itself belong to F.
Only a mate used just once so far can occur, respecting the
same rule at threefold rays. Whenever all 24 vertices are
covered and at least eleven bases present, start the next
test and continue adding bases. Fewer than eleven are ruled
out by [057c](../type-costs/057c-one-and-two-terminal-table.md)
and [056bq](../base-types/056bq-ten-forcing-one.md).

## 4. Simultaneous tests for the forced ones

Generate all independent selections meeting all the bases
with only their within-basis edges imposed. Call a selection
good if it contains F, and bad otherwise. The intersection
of the good selections is exactly F, even after imposing
any subset of the remaining geometric edges. Indeed every
ray outside F is omitted from some actual colouring.
If no good selection remains, reject the branch as well.

Fix a minimal set of additional edges blocking all bad
selections. Each edge has a witness selection blocked only
by this edge. Thus each additional edge still needed joins
two members of some surviving bad selection.

There is an extra test for each individual p in F. Consider
a vertex x outside F of degree below three, ignoring extra
edges to p. Among the remaining edges of the target choose
a minimal subset blocking just the surviving bad selections
omitting p. Those edges together with the ones already
placed make p zero impossible. So by §2 some new edge
incident with x is needed. Its witness is a surviving bad
selection containing x and omitting p. This gives another
list of candidate edges, often quite short.

Branch on a shortest list from either a bad selection or
such a degree test. Reject an empty list. A candidate edge
must have current distance at least four, since all triangles
are already present. Respect the degree bound on Z and use
the square-free inequality

    1 + Σ over neighbours y of x of (deg(y)−1) ≤ 24.

It counts the distinct endpoints of nonbacktracking two-step
walks from x. In particular reserve at least two for every
neighbour, including those still needed to bring the degree
of x to three.

Ban earlier choices in the same list when trying later ones.
For vertices of the same role whose initial neighbours are
identical apart from each other, keep the lexicographically
largest completed adjacency matrix under their transposition.
Compare rows in decreasing vertex order, entries in increasing
order, and reject only on the first possible difference when
both entries there are already decided. At completion apply
the strict projection test once more.

## 5. Verification

From this directory, compile with assertions enabled.
The renamed old entry point may produce a compiler warning
and is never called.

    g++ -std=c++20 -O3 -march=native four_ones.cpp -o /tmp/four-ones
    /tmp/four-ones

Two optional arguments specify an inclusive range of f.
Here are cumulative counts through the indicated f, summed
over b.

| Through f | Shapes | Passing initial good test | Nodes | Final strict tests | Left |
|---:|---:|---:|---:|---:|---:|
| 4 | 302749 | 221521 | 4224596 | 14 | 0 |
| 5 | 326182 | 243370 | 4418060 | 14 | 0 |
| 6 | 328677 | 245865 | 4449416 | 14 | 0 |
| 7 | 328738 | 245926 | 4449537 | 14 | 0 |
| 8 | 328738 | 245926 | 4449537 | 14 | 0 |

All fourteen final candidates already fail by strict
projection comparisons. No interval arithmetic is needed.
