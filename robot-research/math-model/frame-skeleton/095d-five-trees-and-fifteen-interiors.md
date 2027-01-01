# Five trees and fifteen interiors

Work in real three-space with a fixed orthogonal frame. An interior
ray has no zero coordinate. A side joins two perpendicular interiors
whose span contains an axis, whether their common normal is present
or absent. The side forest of [033](033-frame-forest.md) includes
isolated vertices.

**Theorem, computer-assisted.** A ray-critical uncolourable system
with exactly fifteen interiors and ten sides is one of two systems
up to signed permutations of the frame.

| Rays | Pairs | Bases | Construction in [047g](../interior/047g-three-more-interiors.md) |
|---:|---:|---:|:---|
| 33 | 76 | 18 | Modification of Conway–Kochen |
| 35 | 82 | 19 | Modification of Integer 34 |

Ten sides mean five trees. Combining this with
[095c](095c-four-trees-and-fifteen-interiors.md), **at least six
trees are needed** for fifteen interiors in a critical system
through 32 rays. At orders through 30 this holds without
criticality, since [047f](../interior/047f-fourteen-interiors.md)
forces every critical subset to retain all fifteen interiors.

In particular, at a basis x,y,z of an uncolourable system on
n ≤ 30 rays with d(x)+d(y)+d(z) = n−12, at most **nine** bases
disjoint from it can use a ray perpendicular to one of x,y,z.
Write T for the number of geometric bases and r for multiplicity.
At least

    T − 7 − r(x) − r(y) − r(z)

bases consist entirely of interiors, since just r(x)+r(y)+r(z)−2
bases meet x,y,z and each remaining basis using a plane ray
needs its own side. If there are no interior triples, eight
or nine of the disjoint bases must use sides. With eight, the
sides actually used in bases form a two-edge path and six
disjoint edges, by covering all fifteen interiors.

## 1. Restricting the fifteen rays

Use the graph G, root test, and search for necessary relations
of [095b](095b-fifteen-interiors-need-four-trees.md). We assume
criticality. Every interior is on a basis so G has no isolated
vertex. Complete the planes to obtain the necessary test of
uncolourability. Here are the counts, allowing repeated records.

| Sides | Graphs G | After roots | After logs | After intervals |
|---:|---:|---:|---:|---:|
| 10 | 5,017,706 | 4,925,123 | 906,741 | 2,363 |

**None** of the remaining graphs G has an interior triple.
Apply the affine elimination of 047f §3 in units of log(√2).
All fixed rays have integer representatives. First discard
any record fixing two indexed rays to the same direction.
Next look for a copy of the twelve interiors of Conway–Kochen,
then of Peres, then of the thirteen interiors of Integer 34,
allowing signed permutations. The counts by number of indices
fixed are

| Outcome | 12 | 13 | 14 | 15 |
|:---|---:|---:|---:|---:|
| Duplicate | 0 | 0 | 5 | 7 |
| Conway–Kochen | 1,265 | 714 | 102 | 0 |
| Peres | 0 | 0 | 0 | 0 |
| Integer 34 | 0 | 254 | 14 | 0 |
| Remaining | 2 | 0 | 0 | 0 |

## 2. A forced coincidence

Index the rays starting at zero, and the axes starting at one.
Both remaining records give the same four facts.

* The fixed rays 0,1,13 are (1,1,1), (2,−1,−1), (1,−1,1).
* Ray 7 has sign pattern (+,−,+). The projections of 0,7 on
  the plane of coordinates two and three are perpendicular.
* Rays 7 and 8 form a side labelled by the second axis.
* The projections of 1,8 on the plane of coordinates one and
  two are perpendicular.

The two projection facts use the recorded equalities of
unoriented plane-mate classes together with the octant signs.
Equivalently the two absolute coordinate ratios in either
comparison are reciprocal and the relative signs are opposite.

Thus 7 has the form (s,−1,1), s > 0. The side makes 8 its
perpendicular in the span with the second axis, hence

    8 = (s, s²+1, 1).

The last projection requires 2s = s²+1. Therefore s = 1 and
ray 7 repeats ray 13. This is impossible.

For every other viable record §1 places us in 047g. The two
entries there with ten sides give the theorem. The 35 with
eleven sides is different and was counted in 095c.

## 3. Checking

The [checker](../interior/ten_sides.py) reads the
[saved records](../interior/ten_sides.xz), checks the counts
and verifies the hypotheses in §2. Run it from this directory
with assertions enabled.

    python3 -B ../interior/ten_sides.py
    python3 -B ../interior/three_extras.py

The second command checks the classification used at the end,
including criticality and coordinates. It uses SymPy.

For the full search use the C++20 requirements of 095c and
[the replay script](side_order.py). This takes many CPU hours.

    TMPDIR="$HOME/tmp" python3 -B side_order.py --sides 10

The original run first passed the graphs through the root test
and split the surviving graph6 stream by zero-based index modulo
four. The four counts after logs were 223,978, 223,690, 222,643
and 236,430. After an interruption each suffix was replayed from
the beginning of its last graph with a complete output row,
checking the overlap before joining. The command above uses
one uninterrupted stream, pipes the intermediate records into
the log test, and compares the multiset of interval survivors.
