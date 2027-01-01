# Pentagons from the degrees and the third sphere

**Update.** Apply [104c](../projective-incidences/104c-seventy-two-by-pentagons.md)
first. In the table below only columns through 72 at order 29
and through 76 at order 30 are still candidates for real rays.
The identities remain valid for all graphs without four-cycles.

**Result by hand.** In a family of n distinct real rays in
dimension three let m count all perpendicular pairs, T all
orthogonal triples and C all unoriented pentagons of the
perpendicularity graph. Suppose every ray lies in a triple.
For **each** row of this table,

    5C ≥ (2b+2−n)m − an − 3cT + H.                               (1)

| a | b | c |
|---:|---:|---:|
| 156 | 50 | 9 |
| 165 | 53 | 12 |
| 225 | 65 | 12 |
| 252 | 71 | 15 |

The nonnegative integer H counts pairs (x,uv) of a ray and an
edge with **both ends at distance at least three** from x.
Include infinite distances. Even discarding H, (1) gives the
following lower bounds on C.

| n | T | m = 68 | 70 | 72 | 74 | 76 | 78 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 13 | 24 | 56 | 87 | 126 | — | — |
| 29 | 15 | 10 | 41 | 73 | 112 | — | — |
| 29 | 17 | 0 | 27 | 59 | 97 | — | — |
| 30 | 12 | 0 | 16 | 47 | 78 | 114 | 159 |
| 30 | 13 | 0 | 9 | 40 | 71 | 107 | 150 |
| 30 | 15 | 0 | 0 | 26 | 57 | 93 | 134 |
| 30 | 17 | 0 | 0 | 11 | 42 | 78 | 119 |

A dash is beyond [104](../projective-incidences/104-seventy-four-right-angles.md).
No uncolourability hypothesis or enumeration is used. In
particular on 29 rays, thirteen triples and 74 perpendicular
pairs, some ray lies in at least 22 pentagons and some pair
in at least nine. At 30 rays, twelve triples and 78 pairs
the corresponding guarantees are 27 and eleven. See
[052j](052j-four-pentagons-on-ten-rays.md) for what the
overlaps force.

## 1. An identity without coverage

The proof works for a simple graph with no four-cycle, even
one with chords. This holds for real rays by uniqueness of the
common perpendicular. All pentagons are induced. Write dₓ
for degree and rₓ for the number of triangles through x.
Take the set N of neighbours of x, the set S at distance
two, and the remaining set L outside x, N and S. Write
e(L) for its induced edge count. Then

    |L| = n−1 − Σ_{y∈N} dᵧ + 2rₓ.

Indeed the sets of neighbours other than x of the vertices
in N are disjoint. They cover S and 2rₓ vertices of N.

Every vertex of S has exactly one parent in N. An edge in
S between vertices with different parents is a pentagon
through x, uniquely and conversely. This counts all pentagons
through x even when none of their edges lie in triangles.
Compare [052b §1](052b-pentagons-at-a-base.md) for counting
at a triangle.

Edges with a common parent number Σ_{y∈N} rᵧ − 2rₓ. Indeed
every triangle at y avoiding x has the other two vertices
in S, since each edge lies in at most one triangle. Remove
also the edges meeting N and those meeting L. No edge
meets both. The number of pentagons through x is therefore

    C(x) = m − Σ_{y∈N} (dᵧ+rᵧ) + 3rₓ − Σ_{z∈L} d_z + e(L).

Sum over x, using symmetry of distance and the formula for
|L|. With xy running over unordered edges this gives

    5C = 2 Σ_{xy} dₓdᵧ − Σₓ (dₓ²+3dₓrₓ−3rₓ) − (n−2)m + H.        (2)

Thus if the graph is given, just one short count of remote
edges upgrades the degree formula to equality.

## 2. Turning (2) into linear bounds

Assume coverage. Use these charges f(d) for d = 2 through 5.

| a | b | c | f(2) | f(3) | f(4) | f(5) |
|---:|---:|---:|---:|---:|---:|---:|
| 156 | 50 | 9 | −29 | 0 | 15 | 25 |
| 165 | 53 | 12 | −32 | −1 | 15 | 25 |
| 225 | 65 | 12 | −50 | −9 | 12 | 25 |
| 252 | 71 | 15 | −59 | −13 | 11 | 25 |

For d ≥ 6 take the minimum of 2jd−f(j) over j = 2,3,4,5.
For all d,e ≥ 2 and 1 ≤ r ≤ ⌊d/2⌋ we have

    f(d) + f(e) ≤ 2de,
    d f(d) − d² − 3dr + 3r ≥ −a + bd − cr.                       (3)

For degrees through five check directly. The first claim
for two higher degrees follows from f(d) ≤ 10d−25 and
(d−5)(e−5) ≥ 0. For the second at d ≥ 6 use r ≤ d/2,
since 3d−3−c ≥ 0. It remains to check the four quadratics

    (4j−5)d² + (c+3−2f(j)−2b)d + 2a ≥ 0.

Each has reached its increasing part by 7. Their minima
at integers d ≥ 6, found at 6 or 7, are as follows.

| a | j = 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|
| 156 | 240 | 36 | 0 | 24 |
| 165 | 276 | 48 | 0 | 24 |
| 225 | 468 | 114 | 12 | 0 |
| 252 | 576 | 161 | 21 | 0 |

Applying (3) in (2) and summing d and r proves (1).

## 3. Check on examples

As a cross-check I counted pentagons independently at every
vertex by joining different parent groups. Both the local and
global identities agreed on all 21,153 graphs of
[069e](../valuations/069e-finiteness-on-the-controls.md).
For the order-31 graph, n = 31, m = 71, T = 17, C = 70 and
H = 330. This illustrates how much the discarded term can
matter at lower densities. The estimates here alone do not
settle any whole order.
