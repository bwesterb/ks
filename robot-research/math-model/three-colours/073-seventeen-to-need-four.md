# Seventeen covered rays to need four colours

Call a family **covered** if each ray belongs to a base of the
family. Use all geometric perpendicularities in real dimension
three.

**Theorem, computer-assisted.** Every covered family of at most
**16** rays admits a proper three-colouring. At **17** the only
exceptions to three-colourability are the following six shapes,
all rigid.

* Start with the thirteen Yu–Oh rays, the nonzero triples in
  {−1,0,1}³ up to overall sign.
* At **each** of the four body diagonals choose one coordinate
  and multiply it by −2, adding that ray to the family.

All 81 choices work. With body diagonals (1,−1,−1), (1,−1,1),
(1,1,−1), (1,1,1) in this order, write 0,1,2 for the chosen
coordinate, starting at the first. The list up to isometry is

| Choices | Number in the fixed frame |
|---|---:|
| 0000 | 3 |
| 0001 | 24 |
| 0011 | 6 |
| 0012 | 24 |
| 0022 | 12 |
| 0120 | 12 |

These are obstructions to giving **three labels**, with different
labels on every perpendicular pair. Any one label of a proper
three-colouring gives a KS 0/1 colouring, since a base uses all
three labels. The six exceptions above still have KS colourings.
For example choose the first axis, choose one of the two face
diagonals in each coordinate plane containing it, and give the
body diagonals zero. On each newly completed pair choose its
new ray if the face diagonal there was not selected. These
four new rays each have only two neighbours.

## 1. Immediate uses

* In a KS system, split the rays into two parts, each of size
  at most 16 and each covered internally. If there are no
  crossing bases then **at least nine crossing pairs** are
  needed. Indeed take proper three-colourings of both parts.
  The nine choices of one colour per part must all be blocked,
  and a crossing pair can block only one. This also applies
  at size 17 on either side in the absence of the six shapes.
  Internal coverage is automatic when the system is ray-critical
  and no base crosses. No matching assumption is needed.
* If a covered subfamily on at most 17 rays fails the proper
  three-colouring test, its geometry already supplies a rigid
  Yu–Oh frame. For example, through order 31 if every other ray
  touches one of its thirteen poles then
  [049s](../fields/049s-dominating-yu-oh.md) forces CK31.
  The same conclusion holds if every ray is in one of the
  thirteen planes by [049v](../fields/049v-thirteen-planes.md),
  even without the poles present.
* Requiring coverage matters. The thirteen poles alone already
  fail proper three-colouring. Each pair of body diagonals
  admits the eight-ray gadget of [016](../yu-oh/016-virtual-cliques.md),
  so those four rays must all get different labels. To see the
  gadget implication, select their putative common label. In
  each of its two bases two choices are blocked, forcing the
  two remaining perpendicular choices together.

## 2. A small graph computation

Generate all square-free graphs covered by triangles through
order 17, by [051g](../connectivity/051g-low-degree-mates.md).
This includes the perpendicularity graph of every covered family.
Try proper three-colourings recursively in vertex order. A colour
can be used precisely if none of its earlier vertices is a
neighbour. Empty colours are interchangeable.

For every failure run the necessary squared-cosine equations in
[squared_intervals.hpp](../squared_intervals.hpp), depth 12.
The entries lie in [0,1]. Across a base they sum to one, and
across a perpendicular pair they sum to at most one. For a path
p,x,y,q of perpendicular pairs with four distinct vertices,

    c(p,q) = (1−c(p,y))(1−c(x,q)).

Indeed in an x,y frame the representatives of p,q have only the
third coordinate in common. These updates and interval splitting
round outwards, so only a certified contradiction discards a graph.

| Rays | Graphs | Fail proper three-colouring | Left after interval test |
|---|---:|---:|---:|
| 3–11 | 116 | 0 | 0 |
| 12 | 263 | 1 | 0 |
| 13 | 1,279 | 1 | 0 |
| 14 | 7,176 | 14 | 0 |
| 15 | 54,227 | 149 | 0 |
| 16 | 488,458 | 2,274 | 0 |
| 17 | 5,231,704 | 44,469 | 11 |

Every survivor has four vertices of degree two. Remove them
simultaneously. Six remaining graphs are the Yu–Oh graph.
The other five are that graph with just one edge omitted,
between a pair of face diagonals in the same coordinate plane.
The next argument forces that edge in any distinct placement.

## 3. Restoring one perpendicular pair by hand

Use the three axis labels as the coordinate axes. The two face
labels assigned to each coordinate plane lie there, neither on
an axis. Each body label has all coordinates nonzero. A zero
coordinate would propagate to all three along its face contacts.

Suppose the potentially missing pair is in the xy plane. The
ratios y/z of the four body labels are a and −1/a, since the
two face lines in the yz plane are perpendicular. Likewise z/x
has values b and −1/b. All four combinations occur by the
Yu–Oh incidence pattern. The four ratios y/x are therefore

    ab,     −a/b,     −b/a,     1/(ab).

There are at most two values because of the two face contacts
available in the xy plane. The first and last have equal sign,
opposite to the other two. Thus (ab)² = 1 and a² = b², forcing
a² = b² = 1. This gives exactly the thirteen poles, including
the missing edge. In particular only the six full cores can
occur when using the entire geometric graph.

The four body diagonals are uncovered in the core. They are
pairwise nonorthogonal. Each new vertex has degree two and can
therefore cover at most one of them. There must be exactly
one new vertex per body diagonal, completing a pair with a
face diagonal. Its coordinates are precisely as described at
the start. Conversely the new rays are distinct and have just
their two specified contacts, by taking dot products.

To compare the completions, delete the degree-two rays.
The three axes are the only rays in two bases of the core,
so any isometry is a signed coordinate permutation. The table
uses all 24 such transformations up to overall sign.

## Reproduction

Run in this directory, keeping assertions enabled. The last
program checks the cores by graph isomorphism, the six orbits
and their agreement with the six full survivors.

    c++ -O3 -std=c++20 ../connectivity/low_degree_mates.cpp -o /tmp/covered
    c++ -O3 -std=c++20 covered_colours.cpp -o /tmp/covered-colours
    /tmp/covered --list 17 | /tmp/covered-colours | python3 -B seventeen.py
