# Nine of the twelve bases avoid every frame on 29 covered rays

Consider 29 distinct real rays in dimension three, covered by exactly
twelve geometric bases. Impose every perpendicular pair and basis.

**Theorem, computer-assisted.** If the system is uncolourable,
**at least nine bases are disjoint from any three mutually
perpendicular directions**, whether or not those directions occur
in the system. The graph joining bases that share a ray is the
disjoint union of **five paths**, allowing isolated vertices.

In particular no basis consists of three rays that occur twice.
This finishes the 36 patterns with a degree-three vertex in
[flat12](../flat-data/flat12.txt), independently of the total
number of extra perpendicularities.

## 1. Two cases left at an ordinary frame

By [066f §1](../flat-cycles/066f-three-interior-edges.md) the
family is ray-critical, with seven ordinary rays occurring twice
and 22 private rays occurring once. Suppose all three rays of a
basis F are ordinary. Use them as the coordinate axes. An interior
ray has no zero coordinate. By
[056av](../base-types/056av-ordinary-interiors.md) at least three
ordinary rays are interior. At most four are, since the axes have
already used three of the seven ordinary rays. Write p for this
number of ordinary interiors.

The three further bases meeting F each give a perpendicular pair
in a coordinate plane. Of the eight bases disjoint from F, a side
has one plane ray and two interiors, and the rest have three
interiors. Let s count sides, and a count distinct plane rays on
the sides other than members of the three old pairs. As in 056av,

    29 = 9 + a + 24 − s − p,       s − a = 4 − p.

For p = 3 a single plane ray is used twice, either once in an
old pair and once on a side, or on two sides. For p = 4 all
six old pair members and all side normals are private.

## 2. Checking both cases

Use exactly the initial forms of 056av §§1–2. In particular
the generator keeps at least fifteen distinct interiors by
[047f](../interior/047f-fourteen-interiors.md), and still allows
a repeated free normal. Use the extra pair search in 056av §3
with the following restrictions.

* Each ordinary ray with four private mates has at least two
  extra neighbours by [066e](../flat-cycles/066e-ordinary-comparison.md).
* For p = 3, if an extra perpendicular pair joins ordinary rays,
  each end has at most three bases missing it but meeting its
  perpendicular plane, by
  [066i](../flat-cycles/066i-ordinary-extra-matching.md).
  Maintain this upper bound after adding the pair.
* For p = 4, forbid all such extra pairs by
  [066j](../flat-cycles/066j-no-ordinary-extra.md).

Run [stars.py](stars.py) in this directory with assertions and a
C++20 compiler supporting the GNU vector extension.

    python3 -B stars.py 3
    python3 -B stars.py 4

| p | Initial forms | Search nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|
| 3 | 268,168 | 851,437,415 | 1,201,647,233 | 0 |
| 4 | 434,711 | 585,570,115 | 1,922,749,220 | 0 |

The argument does not require the table of incidence patterns.
As a cross-check, delete a degree-three vertex and its neighbours
in the graph of bases. Every ordinary interior gives a remaining
edge. Minimise the number of such edges over the degree-three
vertices. The twenty lines with minimum below three are in 056av.
The remaining lines with a degree-three vertex are as follows.

| Minimum | Lines |
|---:|:---|
| 3 | 16, 21, 22, 23, 35, 36, 38, 43, 47, 50 |
| 4 | 37, 39, 46, 48, 51, 52 |

## 3. Every frame and the path count

When all three directions occur they form a basis. By §2 at most
two axes are ordinary. Hence the frame meets at most three bases,
counting itself. When just two directions occur, they are an
extra perpendicular pair. By 066j at most one is ordinary, again
giving at most three bases. With fewer directions present the
bound is immediate.

The graph of bases therefore has maximum degree two. A cycle
is impossible by [087c](087c-cycles-at-twenty-nine.md). There
are twelve vertices and seven edges, so exactly five components.
Their sizes form a partition of twelve into five positive parts.
This leaves just thirteen possible incidence patterns even
before excluding any individual paths. For instance the partition
4,2,2,2,2 has a perfect matching, already impossible by 066j
as explained in [088 §4](../selection-diameter/088-two-missing-bases.md).
