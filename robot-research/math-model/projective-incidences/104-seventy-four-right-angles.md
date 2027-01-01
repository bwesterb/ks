# At most 74 right angles on 29 real rays

**Update.** The stronger hand proofs [104b](104b-triangles-and-quadrilaterals.md)
and [104c](104c-seventy-two-by-pentagons.md) lower the ceilings
to **72 at 29 and 76 at 30**. The first uses adjacent faces
and the second also uses strips of quadrilaterals.

For n ≥ 4 distinct real rays in dimension three let m count
all perpendicular pairs and let d(x) be their degrees. Then

    28m ≤ n(n+44) − 18.

If the rays are not contained in the union of two planes,
the following stronger inequality holds.

    28m + Σₓ (d(x)−5)(d(x)−6) ≤ n(n+44) − 18.                 (1)

The extra term is nonnegative. Every KS family escapes any two planes by [047](../interior/047-twelve-interior-rays.md).
Here are some immediate limits.

| n | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|
| m at most | 64 | 67 | 71 | 74 | 78 | 82 |

For example, with 29 rays and T geometric bases, the number
of extra pairs is at most **74−3T**, hence at most **35 at
thirteen bases**. For 30 rays the corresponding limits are
78−3T and 39. In a search, one can also apply the inequality
to induced subgraphs. No enumeration or KS lower bound is used.

The improvement over the Melchior argument of
[101e](../frame-quartics/101e-real-mark-graphs.md) comes from
[I. Shnurnikov's proof of Theorem 3, in particular (6), (11)
and (12)](https://arxiv.org/pdf/1203.1296#page=8).
We keep the stronger constant available in that proof once
two pencils are excluded. Using just the constant 8 in the
stated theorem would allow 75 pairs at 29. Here is the full
argument for straight lines.

## 1. From arrangements to pairs

A pencil is a family of lines through one point. In a real
projective arrangement of n lines not covered by two pencils,
let tᵢ count vertices of multiplicity i. Section 2 proves

    t₂ ≥ 9 + Σ_{i≥3} (2i−15/2) tᵢ.                            (2)

Since Σ i(i−1)tᵢ = n(n−1), this gives

    Σ_{i≥3} (i²+3i−15) tᵢ ≤ n(n−1) − 18.                      (3)

Use the arrangement of polar lines x⊥. A point x of our ray
family lies on d(x) lines. The summands of (3) are positive,
and d²+3d−15 is negative for d ≤ 2. Hence

    Σₓ (d(x)²+3d(x)−15) ≤ n(n−1) − 18.

Expand d²+3d−15 as 14d−45+(d−5)(d−6) to obtain (1).

In the exceptional case the rays lie in two planes. Partition
them between the planes, assigning an intersection ray just
once. Pairs in the parts form matchings. Cross pairs form a
matching unless the planes are perpendicular, when every cross
pair uses one of the two plane normals. In either case there
are at most n cross pairs and m ≤ 3n/2, sufficient for n ≥ 4.

## 2. The arrangement inequality

Call a vertex ordinary at multiplicity two, heavy at multiplicity
at least three. Write pⱼ for the number of faces of size j.
Edges join consecutive vertices on each projective line.
All faces are polygons with at least three sides, as seen by
lifting the arrangement to great circles. Three nonconcurrent
lines suffice to put each closed lifted face in an open
hemisphere, where it projects to a convex polygon. Euler's
formula and the edge count give

    P = Σ_{j≥4} (j−3) pⱼ = t₂ − 3 − Σ_{i≥3} (i−3)tᵢ.

Let X count edges with two ordinary ends and Y those with two
heavy ends. Subtract the counts of incident edge ends of the
two types to obtain

    X = 2t₂ + Y − Σ_{i≥3} i tᵢ.                                 (4)

Let F consist of nontriangular faces with at least one ordinary
corner. Write S for the number of heavy corners in F, counted
with multiplicity. We show

    X + S ≤ 3P,            2Y + 2S ≥ 3 Σ_{i≥3} tᵢ.              (5)

Together with (4) this gives (2) by substitution.

### Counting edges with ordinary ends

An edge with both ends ordinary has at least one incident face
in F. Indeed if both faces were triangles, their opposite
vertices would be the same projective point, the meeting of
the other two lines at the ends. One of those two lines would
then have only that point and the ordinary end as vertices.
All lines but the edge line would pass through that point.

Call such an edge double if both incident faces are in F.
Every all-ordinary quadrilateral has at least two double edges.
In fact if a pair of opposite edges each borders a triangle
outside, those two triangles have the same apex, the meeting
of the other two side lines. Travelling along either of these
lines from the apex through the two ordinary corners and back
to the apex exhausts it. All lines except the two opposite
edge lines would pass through the apex. These two exceptional
possibilities are excluded by the two-pencil hypothesis.

A mixed face in F with j sides contributes at most j−1 to the
sum of its heavy corners and its ordinary-ordinary edges.
An all-ordinary face contributes j. On adding over F, each
double edge was counted twice. There are at least as many
double edges as all-ordinary quadrilaterals, since each such
quadrilateral needs two and an edge touches only two faces.
Thus X+S ≤ 3p₄ + Σ_{j≥5} j pⱼ ≤ 3P.

### Counting at a heavy vertex

Remove the lines through a heavy vertex v. The remaining lines
are not concurrent by hypothesis, so v is inside a convex face
of the reduced arrangement, with at least three corners. Draw
the removed lines back in this face. A half-line from v reaches
a heavy neighbour exactly when it hits a corner. An open sector
between consecutive half-lines containing a corner gives a
nontriangular face at v. It is in F when at least one of the
two bounding half-lines hits the interior of a side.

Write h for the number of corners hit and f for the number of
incident faces in F. Then h+2f ≥ 3.

* For h ≥ 3 this is immediate. For h = 1 there is an unhit
  corner, and every sector has an ordinary end.
* For h = 2 a sector whose two ends are hit corners cannot
  contain all the other corners. Otherwise the entire polygon
  would lie in a wedge of angle below π at its interior point v.
  Thus some unhit corner gives a face in F.
* For h = 0 the same wedge argument requires at least two
  sectors containing corners.

Summing gives the second part of (5). This use of a polygon
after deleting the pencil is where it matters that two pencils
do not cover the arrangement.
