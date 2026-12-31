# Three- and four-edge cuts through 31 rays

**Theorem, partly computer-assisted.** Let G be the full perpendicularity
graph of a ray-critical real KS system on at most 31 rays. A cut
means all edges between the two nonempty parts of a vertex partition.

1. **Every three-edge cut isolates a ray or a base.** In the latter
   case the base consists of three private degree-three rays, with
   distinct outside neighbours all forced to one on the rest.
2. **Every four-edge cut has a side with at most nine rays.**
   If both sides have at least four rays, either there is a three-edge
   cut isolating a base somewhere in G or there is a two-vertex cut.
   The latter must have one of the explicit sides of
   [054b](054b-two-vertex-cuts.md).
3. More precisely, for a four-edge cut with both sides of size at
   least four, the smaller side has one of the following sizes.
   A crossing base is one meeting both sides.

| Crossing bases | Possible sizes | Further condition |
|---:|:---|:---|
| 0 | 6, 8 | Explicit shapes below, each containing a three-edge-cut base |
| 1 | 4, 7 | A ray plus one or two bases, each giving a three-edge cut |
| 2 | 8, 9 | A two-vertex cut, with 9 possible only at order 31 |

These are necessary conditions. No existence of any of the
listed cuts in an actual system of this order is asserted.

## 1. Small boundary types

We use the following inputs.

* Every vertex is in a base and has degree at least three, by
  restoration after deleting it. Any cut of size k with both
  parts of size at least two uses at most k−2 edges at one vertex,
  by [051](../connectivity/051-cuts-and-types.md). Otherwise deleting
  that vertex and at most one edge would disconnect the graph.
* Every prescription of two zeros is possible through order 19
  by [051c](../connectivity/051c-sharp-two-zeros.md). Each single
  zero is possible through order 22 by
  [037b](../prescribed/037b-forced-one.md). Each single one is
  possible through order 19, and any ordered 10 prescription
  through order nine, by 051.
* On at most ten rays, a prescribed triple can be forbidden 000
  only if it is a base. At eleven rays at most one triple outside
  the bases can be forbidden 000. In particular on any four marks
  at most two of their triples can be forbidden 000, since at most
  one of the four triples can itself be a base.
* On at most eight rays take an inclusion-minimal set of marks
  which cannot be zero together. Then restrict to a smallest
  subsystem containing the marks which still forbids those zeros.
  The possibilities up to relabelling are exactly the following
  at the level of square-free graphs.

| Marks | Rays | Bases | Extra edges |
|:---|---:|:---|:---|
| 0,1,2 | 3 | (0,1,2) | none |
| 0,1,2,3 | 6 | (0,1,4), (2,3,5) | 4–5 |
| 0,1,2,7 | 8 | (0,4,7), (1,3,7), (2,5,6) | 3–6, 4–5 |

The last two facts are checked by `zero_test` in
[boundary.py](boundary.py), with the graph counts in
[054 §3](054-three-terminal-costs.md). Indeed every ray outside
all bases can be deleted and restored at zero. Such a marked ray
would be redundant. Thus for the eleven-ray test we may discard
all uncovered vertices first, and for the eight-ray test every
vertex is covered. For the latter, enumerate all sets of at least
four marks. Require that every marked singleton occurs as the
only one on the marks, but all zeros do not. Require also that
deleting any unmarked vertex allows all those zeros. There are
just two hits with four marks, as listed, and none with more.
The three-mark case follows from the preceding fact. At eleven
rays, each of the two graphs with a non-basis triple forbidden
000 has just one such triple. [examples.py](examples.py) realises
both by integers. They have four bases each.

## 2. Three edges

Suppose both sides contain at least two vertices. The edges are
a matching by 051. In particular no base crosses. If both sides
have at most nineteen vertices, assign zeros at two endpoints
on one side and at the third on the other side. The two colourings
combine. Thus one side A has at least twenty rays and B has at
most eleven.

Every endpoint in A is forced one there, since otherwise two
zeros on B would suffice. Thus |A| ≥ 23, giving |B| ≤ 8.
The three endpoints in B must be forbidden 000, so they form
a base. This base and A alone are uncolourable. By criticality
they exhaust G. All claims about its neighbours and degrees follow.

## 3. Four edges without crossing bases

Assume both original sides have at least four vertices. As above
one side A has at least twenty rays, since otherwise the four
edges could be covered by two zeros on each side. Thus B has
at most eleven. It has at least three distinct boundary vertices
by the two-zero theorem.

If there are three boundary vertices on B, every colouring of A
must block all three by selected neighbours. At least one of the
three has just one neighbour across the cut, which is forced one.
If there are four, there is some triple of them which admits 000
in B by §1. The neighbour of the fourth is then forced one in A.
In all cases |A| ≥ 23 and |B| ≤ 8.

If three boundary vertices form a base, every colouring on A
must block all three. Indeed any set of at most three blocked
vertices missing one of them can be made zero in B. A different
triple of the four cannot itself be a base. Thus A and this
base alone suffice, contrary to |B| ≥ 4. In all other cases
all four boundary vertices are blocked in every colouring on A.
The four zeros are forbidden in B but each triple admits 000.
Criticality leaves just the six- or eight-ray case of §1.
In the six-ray graph either base has a three-edge cut. In the
eight-ray graph the base (2,5,6) does.

## 4. Exactly one crossing base

Write x for the single vertex of that base on one side. Make
two overlapping pieces by adding a copy of x to the other side,
where it completes the crossing base. Both pieces carry the
induced graph. The copy has degree two in its piece because x
has at most two edges across the cut. The only other constraints
between the pieces are the two remaining cross edges. Neither
uses x. The pieces overlap in x and their orders add to n+1 ≤ 32.

If both pieces had order at most nineteen, prescribe x zero
in each and cover one of the two extra edges by a zero on each
side. Thus the larger piece W has order at least twenty and
the smaller L at most twelve. W forces a value on x. Otherwise
set both cross endpoints in L zero, then choose the matching
value of x in W.

If W forces x zero, both its cross endpoints are forced one,
since a single zero there would allow x and at most one more
ray to be prescribed zero in L. Thus |W| ≥ 23 and |L| ≤ 9.
The three zeros required in L must form a base. This base and
W alone contradict colourability. A side would have size at most
three, contrary to our assumption.

Consequently W forces x one. Again |W| ≥ 23 and |L| ≤ 9.
Both other cross endpoints in W are forced one, since a 10
prescription in L is always possible. In L−x we must therefore
be unable to set all of the following rays zero.

* The neighbours of x in L.
* The endpoints in L of the two extra edges.

Indeed an extension with those zeros would give x one and combine
with any colouring of W. Apply the last test of §1 on at most
eight rays. By criticality L−x must itself be the small subsystem
in the table, since W already contains x.

If the copy of x is in L, its two neighbours in L−x are adjacent
and have no common perpendicular there. There are at most four
required zeros. The three-ray graph is impossible because the two
neighbours already have x as common perpendicular. In either
four-mark graph all four zeros must be used. No two adjacent marks
there lack a common perpendicular in the graph. This is impossible
as well.

So the copy is in W. On deleting it, **every** colouring of W−x
extends to W, since this copy is in one base and has degree two.
Thus the other cross endpoints of W are still forced one in W−x.
We get |W−x| ≥ 23 and |L−x| ≤ 7. Only the single base and the
two bases joined by an edge remain in the table. The ray x has
at most one neighbour in each such base. In the single-base case
all three members must be covered by the two cross edges and a
neighbour of x. In the two-base case all four marked vertices must
be covered by the two cross edges and one neighbour of x in each
base. Thus each base has a three-edge cut. The original small
side L has size four or seven.

## 5. Two crossing bases

Each base contributes two edges and different bases cannot share
an edge. Let p and q be the respective single vertices on their
sides. They are distinct, since no vertex has more than two cross
edges. Removing them disconnects G. Restore both to both sides
and apply 054b. At the side receiving a copy of a terminal, that
terminal belongs to a base. It has degree two there since p and q
are nonorthogonal by 054b and there is no further cross edge.

The eight-ray graph in 054b has both terminals outside bases.
Thus neither is a copy in this small side, which originally had
eight vertices. In the ten-ray implication graph only q occurs in
a base among the two terminals. At most q is a copy. If neither
is a copy, then q is a degree-two copy in the 23-ray side forcing
p to one. Deleting q preserves this forced one, since any colouring
can restore a degree-two vertex in a base. This contradicts 037b.
Hence q alone is a copy on the small side and its original order
was nine. This requires n = 31 by 054b.

## Use

Except for single rays and bases of degree-three rays, **every
vertex partition needs at least four cross edges**. If the
enumeration also excludes such bases and two-vertex cuts, every
partition with at least four vertices on each side needs **five**.
The latter statement is conditional on those two structural
exclusions. The proof does not estimate how often a SAT search
encounters these cuts.
