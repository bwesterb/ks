# Triangles and quadrilaterals reduce the incidence bound

**Theorem by hand.** Among n ≥ 4 distinct real rays in
dimension three, the number m of perpendicular pairs satisfies

    88m ≤ 3n² + 137n − 50.

If all degrees d(x) are at least three, the stronger conclusion is

    88m + 3 Σₓ (d(x)−5)(d(x)−6) ≤ 3n² + 137n − 50.             (1)

| n | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|
| [104](104-seventy-four-right-angles.md) | 64 | 67 | 71 | 74 | 78 | 82 |
| Here | 62 | 66 | 69 | 73 | 76 | 80 |

This strengthens the real projective argument of 104. We count
ordinary corners in triangles, then compare adjacent quadrilaterals
along two fixed lines. The ceiling of 73 alone simplifies the
proof of the two-hole result in [062d](../frame-cover/062d-two-holes-through-twenty-nine.md).
In particular its restoration step is no longer needed.

## 1. Arrangement inequality

In a real projective line arrangement assume each line contains
at least **two heavy vertices**, meaning points where at least
three lines meet. Other vertices are ordinary. Use the notation

    t = t₂,    h = Σ_{i≥3} tᵢ,    D = Σ_{i≥3} i tᵢ,

where tᵢ counts vertices of multiplicity i. We will prove

    3t ≥ 7D − 25h + 25.                                        (2)

The hypothesis guarantees at least three nonconcurrent lines.
The faces are polygons as in 104 §2. There are 2t+D edges.
Euler's formula, then counting the sides of faces, gives the
total face count F and total excess P as

    F = 1+t+D−h,       P = Σ_{faces} (j−3) = t−3−D+3h,

where j is the number of sides.

An edge with both ends ordinary cannot border two triangles.
Both triangles would have the same apex, the meeting of the
other two lines at the ends. Following either of those lines
from the apex to an ordinary end and on to the apex exhausts
that projective line with at most one heavy vertex.

For each nontriangle f write

* h_f for its number of heavy corners,
* t_f for its number of edges having ordinary ends and a
  triangle on the other side,
* s_f for its number of edges having ordinary ends and a
  nontriangle on the other side.

Let M count triangles with three ordinary or three heavy
corners. The number of ordinary corners of a triangle is
**one plus the number of its edges with ordinary ends**,
less one if it is counted in M. This follows by checking
the four possible numbers of ordinary corners.

Each ordinary vertex has four incident corners. Each triangle
edge with ordinary ends contributes to exactly one t_f. Thus

    4t = F − M + Σ_nontri (j−h_f−1+t_f).

The quantity we need is therefore exactly

    Δ = F + 5P − 4t = 2t−4D+14h−14
      = M + Σ_nontri (4j−14+h_f−t_f).                            (3)

## 2. Following the two sides

Let Q be the all-ordinary quadrilaterals. For each f in Q mark
the edge opposite each of the t_f edges. The following two
observations use that each corner on f is ordinary, so the two
side lines continue into the adjacent polygon.

* A marked edge cannot border a triangle outside f. Otherwise
  the two triangles on opposite sides have the same apex, at
  the intersection of the other two side lines. On one of
  these lines the complete list would be the apex, two
  ordinary corners, and back to the apex. Thus t_f ≤ 2.
* Two quadrilaterals cannot mark the same edge. On continuing
  the two lines through the endpoints of that edge, the
  triangles on the far sides again have the same apex.
  The list on either line now consists of the apex, **three**
  ordinary corners and back to the apex.

Both forbidden lists leave at most one heavy vertex on a line.
Each marked edge contributes twice to the s_f sum. We have

    2 Σ_{f∈Q} t_f ≤ Σ_nontri s_f.                               (4)

## 3. Adding the faces

Every nontriangle satisfies

    2(4j−14+h_f−t_f) − (j−3) ≥ s_f/2 − [f∈Q] t_f.               (5)

For Q, substitute s_f = 4−t_f and use t_f ≤ 2. For any other
quadrilateral with some ordinary corners, t_f+s_f ≤ 3−h_f
and h_f ≥ 1 suffice. The all-heavy quadrilateral is immediate.
For j ≥ 5 use t_f+s_f ≤ j−h_f. The left minus the right is
at least 5j−25+4h_f.

Now (3)–(5) give 2Δ ≥ P, exactly (2).

## 4. Returning to rays

Use the n lines polar to the given rays. For minimum degree
at least three, each ray is a heavy vertex with multiplicity
equal to its degree. Each polar line contains at least three
such vertices. Use 2t + Σ_{i≥3} i(i−1)tᵢ = n(n−1) in (2) to get

    3n(n−1) − 50 ≥ Σ_{i≥3} (3i²+11i−50)tᵢ.                     (6)

Every coefficient is positive. Keep only the n given rays.
Expanding 3d²+11d−50 as 44d−140+3(d−5)(d−6) gives (1).

For the bound without a minimum degree, first check
4 ≤ n ≤ 7. Counting paths of length two by their ends gives
Σ d(d−1) ≤ n(n−1), so 4m ≤ n(1+√(4n−3)) by Cauchy.
This suffices at each of those orders. At larger n, if a ray has
degree at most two, delete it and use induction. The right
side of (1) increases by 6n+134 ≥ 176. Since (d−5)(d−6)
is nonnegative at every integer degree, this proves the
claimed bound for arbitrary families.

## 5. Effect on 29 rays

Apply the first average of 062d §2, using its same upper
bounds g₂ and g₃. Any **covered** family of 29 rays has
mean number of erasures at most

    28 g₂ + 30 g₃ ≤ 2.990623611670.

Here each vertex uses just one of its bases, and the bound
on splits into two halves is independent of every other
vertex. There is no restriction on the degree triples in
the cover. A proper three-colouring with at most two holes
follows. Only the single-ray integral of 062d is used.
The bound also means that the 74-pair and 77–78-pair
applications at 29 and 30 rays in
[052j](../odd-holes/052j-four-pentagons-on-ten-rays.md)
are now excluded before one needs to find their grids.
