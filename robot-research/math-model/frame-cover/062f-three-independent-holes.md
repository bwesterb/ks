# Three independent holes through order thirty

**Theorem, using computer-assisted constants.** Every family of
at most thirty distinct real rays in dimension three has a
proper four-colouring with one colour used **at most three
times**. Equivalently one can leave at most three pairwise
nonperpendicular holes in a proper three-labelling.

No coverage is assumed. The independence matters because we
can now use the fourth class in the path test of
[060h](../holonomy/060h-six-alternating-paths.md).
In an uncolourable family each of those paths using
the fourth label needs at most three contacts, since it
uses one distinct ray of that label per contact.

The argument starts with at most three equal-label edges.
Choosing which end to erase on each edge has one possible
obstruction, two triangles joined by an edge. A short
integral rules it out in the frame we choose.

## 1. Choosing a frame

Give a ray the index of its largest absolute coordinate in
a uniformly random orthogonal frame. Ignore ties of
probability zero. A conflict is a perpendicular pair with
equal indices. Call it flagged if the common perpendicular
is present and its largest absolute coordinate, on a unit
representative, is less than 1/√2. Write C for the number
of conflicts, B for the number flagged.

For each edge the conflict probability is at most 0.05018771
by [062c §3](062c-three-neighbours.md). The probability of a
flag is at most 0.001753 by §3 below. There are at most
76 edges by [104b](../projective-incidences/104b-triangles-and-quadrilaterals.md).
Each edge lies in at most one triangle, so at most 75 edges
can be flagged. Consequently

    E(C+B) ≤ 76 · 0.05018771 + 75 · 0.001753 < 4.

Choose C+B ≤ 3. In particular with three conflicts none
can be flagged. A triangle cannot consist of conflict edges
since the three squared entries in any column sum to one
and a strict row maximum has square greater than 1/3.

## 2. Choosing independent holes

We want an independent set in the **full** graph meeting
all conflict edges. Erase that set and give it the fourth
colour. Use throughout that two rays have at most one
common perpendicular in the family.

For a star of conflicts take its centre. For a path of
three conflicts, take one of the two alternating pairs of
vertices. At least one pair is independent or both chords
would be present, giving a square. Two disjoint edges admit
nonadjacent representatives, again by absence of squares.

For two conflicts at x and a separate conflict uv, take x
and a non-neighbour among u,v if possible. Otherwise x
completes a triangle with u,v. Take both leaves of the star
and u. The leaves cannot be adjacent since this would give
a triangle of conflicts. Neither leaf is adjacent to u by
uniqueness of the common neighbour of x and u.

It remains to consider three disjoint conflict edges.
If between each two there is at most one further edge,
each such edge rules out just two of the eight choices of
one representative per conflict. At least two choices
remain.

Otherwise two further edges have a common end x, since
two disjoint ones would make a square. Name the conflicts
xx′, uv, yz, with x adjacent to u and v. Then x′ cannot
be adjacent to either u or v, as a second common neighbour
would result. Also x′ cannot be adjacent to **both** y and z.
Indeed x and x′ would be the third rays of the two bases
on uv and yz respectively. They are perpendicular with
the same largest coordinate index. At least one has largest
absolute coordinate below 1/√2 by the projection inequality,
ignoring equalities of probability zero. This would flag
one of uv,yz, contrary to the frame choice.

Take x′, then an available member of yz. It cannot be
adjacent to both u and v since x is their common neighbour.
This gives the required independent triple.

## 3. Bounding the flag probability

Fix a basis x,y,z and ask that y,z have the same largest
index while x has maximum absolute coordinate below
c = 1/√2. First take the common index to be 3. Use absolute
third coordinates

    d = |x₃|,    a = |y₃| = √(1−d²) cos φ,
                  b = |z₃| = √(1−d²) sin φ,

where we fold by interchanging y,z so 0 ≤ φ ≤ π/4.
Then d is uniform on [0,1] and independently φ is uniform
on this interval. Both a,b must exceed 1/√3, so d < 1/√3.
Write t = tan φ.

The remaining uniform spin rotates all three projections
together in the horizontal plane. Use period π/2 and
centre the allowed intervals on diagonals of this plane
as in 062c. The interval for x to have both horizontal
coordinates below c in absolute value has half-width

    U = π/4 − atan √(1−2d²).

For the smaller third entry b to be the largest entry in
its row, the half-width is

    V = π/4 − atan √(1/b²−2)     when b > 1/√3.

Indeed divide the coordinate threshold by the horizontal
projection length in each case and take the angle from the
nearest axis. The distance between the interval centres
modulo π/2 is

    δ = atan(db/a) = atan(dt).

The horizontal projections of x and z have dot product
of magnitude db and determinant of magnitude a by the
cofactor identity. Thus they differ from a right angle
by δ. Since U ≤ π/12, V ≤ π/4 and δ ≤ π/6, there is no
positive overlap via the longer way round the circle.

Drop the remaining spin test at y. With
L = max(0,min(2U,2V,U+V−δ)), using zero if b ≤ 1/√3, the
probability for any common index is at most

    (24/π²) ∫₀^{1/√3} ∫₀¹ L dt dd / (1+t²).

The factors are three indices, density 4/π in φ, and
spin density 2/π. On each square of the 1024 by 1024
unit grid take U at the largest d, V at the smallest d
and largest t, δ at both lower endpoints and 1/(1+t²)
at the lower t. These are valid by monotonicity of the
expressions, in particular b² = (1−d²)t²/(1+t²).

[gap_third.cpp](gap_third.cpp) uses the outward-rounded
integer routines of [gap_angles.cpp](gap_angles.cpp)
from 062c. Each summand is rounded upwards in units of
2⁻³⁶, then the total uses the lower endpoint for π.
The 128-bit products fit since L is at most π/2 and
24 · 1024² · 2 · 2⁷² · 10⁸ < 2¹²⁷.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-062f.XXXXXXXX")
c++ -O3 -std=c++20 gap_third.cpp -o "$w/third"
"$w/third"
~~~

The upper bound is 175,258 in units of 10⁻⁸.

## 4. A necessary matching when two holes never suffice

Suppose now that m ≤ 79 and no two vertex deletions give
a proper three-labelling. Every tentative labelling with
at most three conflicts has exactly three and they form a
matching, since two edges with a common end can be covered
by one hole. All eight choices from a matching give
deletion triples, even without requiring independence.

For any list of up to 79−m specified edges, add one to the
cost of a conflict on each of them and omit B. The expected
cost is at most 79 · 0.05018771 < 4. Thus some matching
as above avoids the specified edges. Iterating yields at
least 1+⌊(79−m)/3⌋ **edge-disjoint matchings** of three
conflicts each. Also any set of rays inducing at most 79−m
edges can be kept entirely labelled, by avoiding its
internal edges and then erasing outside it. In particular
on 30 rays one can keep any three specified rays.

Each conflict edge xy has an additional property. Delete
one end of each of the other two conflicts, in any way,
and remove the edge xy. The resulting graph is properly
three-colourable, and **every** proper three-colouring of
it assigns x and y the same label. Otherwise just two
vertex deletions would suffice in the original graph.
For either alternative label the two-colour subgraph
connects x and y, since switching on one component would
separate their labels. The resulting even paths have
length at least four when xy is in no basis. Even for a
basis edge at most one of the two labels allows length
two, by uniqueness of the common normal.

In particular [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
puts **all sets through 31 rays** under the 79-edge limit,
giving three holes also at 31. The independence assertion
of §§1–3 here is through 30.
