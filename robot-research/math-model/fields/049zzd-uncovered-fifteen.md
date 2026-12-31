# Fifteen rays without a coverage assumption

Use distinct real rays in dimension three and all geometric
perpendicularities. A proper three-colouring assigns different
labels to perpendicular rays. It induces three KS colourings
by selecting each label class. Its failure need not preclude
a KS colouring.

**Theorem, partly computer-assisted.** Up to orthogonal
transformations there are precisely **two** inclusion-minimal
failures of proper three-colouring through order fifteen.

* The thirteen Yu–Oh rays, the nonzero sign triples in
  \(\{-1,0,1\}^3\) up to sign.
* The rigid fifteen rays below. Their field of squared cosines
  is \(\mathbb Q(t)\) where \(t^3=t+1\) and \(t>1\).

The latter system has four bases and six rays lying on none.
It needs exactly **four** new rays for coverage. In particular
it occurs in none of the eighteen-ray covered exceptions
of [073c](../three-colours/073c-eighteen-covered-rays.md).

Thus a family of at most 31 rays containing two disjoint
failures of proper three-colouring must contain a Yu–Oh copy
or the rigid fifteen. If one chooses minimal failures inside
the two parts, their possible sizes are

    13 + (13, 15, 16, 17, 18)
    15 + (15, 16).

The smaller member's geometry is now fixed in every case.

## 1. Enumeration

An inclusion-minimal failure has minimum degree at least
three, since a vertex of smaller degree can be coloured last.
There is no four-cycle, since two distinct rays have a unique
common perpendicular. Enumerate these graphs with nauty's
geng. No coverage filter is made. Test proper three-colouring
on the graph and after each vertex deletion. In each recursive
step try the first uncoloured vertex in each compatible label
class, allowing just one empty class by symmetry. A failure
with all deletions colourable is called critical in the table.

On those graphs use the necessary squared-cosine equations
of [073 §2](../three-colours/073-seventeen-to-need-four.md).
All graph edges are required perpendicularities. The interval
filter also allows further perpendicularities and coincidences,
so only exclusion is conclusive.

| Order | Graphs | Fail | Critical | Survive depth 12 | Survive depth 40 |
|---:|---:|---:|---:|---:|---:|
| 4–9 | 0 | 0 | 0 | 0 | 0 |
| 10 | 5 | 0 | 0 | 0 | 0 |
| 11 | 9 | 0 | 0 | 0 | 0 |
| 12 | 57 | 1 | 1 | 0 | 0 |
| 13 | 503 | 3 | 2 | 2 | 2 |
| 14 | 6059 | 18 | 13 | 0 | 0 |
| 15 | 91433 | 258 | 189 | 1 | 1 |

The two rows on thirteen vertices are Yu–Oh and Yu–Oh
minus one edge between face diagonals. In any placement
the omitted edge is forced, and both graphs give the same
geometry, by [073 §3](../three-colours/073-seventeen-to-need-four.md).

## 2. Solving the fifteen-vertex survivor

The four bases, with labels starting at zero, are

    0 5 13     1 6 14     1 9 13     2 11 14.

Take labels \(1,9,13\) as the coordinate axes. Using sign
choices on the first and third axes, set

\[
  5=(a,1,0),\quad 0=(1,-a,0),\quad
  14=(0,1,b),\quad 6=(0,-b,1),\qquad a,b>0.
\]

The entries used to normalise are nonzero by distinctness.
Each further row gives a label and its two earlier neighbours.
Their common normal uniquely determines the new label.

| Label | Neighbours | Representative |
|---:|---|---|
| 11 | 5,14 | \((b,-ab,a)\) |
| 2 | 14,11 | \((a(1+b^2),b^2,-b)\) |
| 10 | 5,6 | \((1,-a,-ab)\) |
| 4 | 9,11 | \((a,0,-b)\) |
| 3 | 9,10 | \((-ab,0,-1)\) |
| 8 | 0,14 | \((-ab,-b,1)\) |
| 12 | 4,6 | \((-b^2,-a,-ab)\) |
| 7 | 2,13 | \((b^2,-a(1+b^2),0)\) |

There are two remaining edges. Perpendicularity of 3 and 8
requires \(a^2b^2=1\). That of 7 and 12 requires
\(b^4=a^2(1+b^2)\). Thus \(a=1/b\) and \(t=b^2\)
satisfies \(t^3=t+1\). Any positive root exceeds one, and
the polynomial is strictly increasing there. It has no
rational root, so the positive solution has degree three.

For exact verification take coordinates in the scaled basis
\(e_1,b e_2,e_3\) with metric \(\operatorname{diag}(1,t,1)\).
Labels 5 and 14 may now be represented by \((1,1,0)\)
and \((0,1,t)\). The table constructs all remaining rays
over \(\mathbb Q(t)\) by crossing metric duals. Reducing
products modulo \(t^3-t-1\) verifies distinctness and the
exact perpendicularity graph. Hence this is a genuine
critical system. All squared cosines belong to that cubic
field, and the squared cosine of 1 and 5 is \(1/(1+t)\),
which generates it.

## 3. Covering the six unused labels

The six labels on no basis induce the paths
\(8,3,10\) and \(4,12,7\). Each new ray meets at most
two old labels perpendicularly. For this last assertion
the checker takes the common normal of each old pair and,
if it is new, counts its old neighbours. Covering all six
with three additions would therefore require a perfect
matching of those paths, impossible. Indeed each of the
six labels would have to use just one new neighbour in
its new basis and the six new incidences would be fully
used. Four additions suffice by completing the four path
edges.

## Reproduction

Run in this folder with assertions enabled and geng on PATH.
The final check uses graph isomorphism, so a change of
labelling by geng is harmless.

    c++ -O3 -std=c++20 critical_colours.cpp -o /tmp/critical
    for n in $(seq 4 15); do geng -qfd3 "$n"; done |
      /tmp/critical | python3 -B critical_fifteen.py
