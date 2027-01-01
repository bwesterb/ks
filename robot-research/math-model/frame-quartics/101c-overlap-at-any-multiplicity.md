# Circle overlap at arbitrary multiplicity

The circle average of [101b](101b-the-axial-quartic-through-thirty-one.md)
extends to **arbitrary heights, unequal gaps at a shared ray
and any number of bases per ray**. We also obtain larger
credits at shared rays outside cycles. This is a general
inequality for one rule. It does not by itself give a ray
bound.

Take any finite real ray family in dimension three with
required bases and all perpendicularities. Give some rays
open arcs on a circle of circumference 2π. Call these rays
active. At a given angle choose all rays whose arcs contain
it. Assume the arcs of perpendicular rays are disjoint.
For example use a generic pole and a rule satisfying
[101b §2](101b-the-axial-quartic-through-thirty-one.md#2-selecting-from-the-circle).
The common quartic value from that note is not needed.
An inactive ray has no arc.

## 1. Two lengths at a slot

Write f(x) for the half-width at a ray, zero if inactive.
For a required basis B let

    L(B) = π − Σ_{x in B} f(x).

The missed angles of B have length 2L(B). Mark them from
the active slots as follows.

* With at least two active slots, each gap between successive
  arcs can be marked **in full from each end**. Thus a slot
  x has two marks, one clockwise from the clockwise end of
  its arc and one anticlockwise from the other end. The
  lengths g⁺(x,B), g⁻(x,B) may differ.
* With just one active slot, split the complement equally
  between the two directions, of length π−f(x) each.
* With no active slot there are no marks. At inactive slots
  set both lengths to zero.

Any mark may also be shortened at its far end. One may
include a zero-width active arc as a point if it lies
outside the other arcs of the basis, as in 101b. Such
points split gaps in the same way, breaking any ties
in cyclic order consistently within B. Disregard endpoints,
which have measure zero.

At each ray x and in each direction separately, sort its
incident lengths in decreasing order g₁ ≥ ⋯ ≥ gᵣ ≥ 0,
where r is its multiplicity. For h ≥ 1 define

    C(h) = h/2 − 1/(2(h²−h+1)),         C(0) = 0,
    Φ(g₁,…,gᵣ) = Σ_{h=1}^r (C(h)−C(h−1)) gₕ.

Thus C(1) = 0. Write Φ⁺(x),Φ⁻(x) for the two values.

**Theorem, by hand.** In an uncolourable family every
such rule satisfies

    Σ_B L(B) − (1/2) Σ_x (Φ⁺(x)+Φ⁻(x)) ≥ π.                      (1)

There is a stronger version for bridges in §3. It includes
the full credit at one-active bases in 101b.

## 2. A bipartite graph at one angle

Fix an angle outside all endpoints. Make **one edge per
missed basis**. Its two ends represent the clockwise and
anticlockwise marks of this basis applying at the angle.
There is at most one mark of each kind, since the angle
is in just one gap. Each end with a mark carries the ray
of that mark. Identify equal rays **on the same side**.
An end with no mark stays a separate vertex of degree one.

This is a simple bipartite graph without a four-cycle.
Indeed a pair of marked ends in one basis must use distinct
perpendicular rays, determining that basis. A four-cycle
would have four distinct rays, since opposite vertices
on the same side are distinct and adjacent rays are
perpendicular. Its opposite rays would then have two
distinct common perpendiculars. A physical ray may in
principle appear on both sides of the graph. That does
not affect either argument.

Consider a connected component with m edges and bipartition
sizes a,b. There are no isolated vertices. For degrees h
on the first side, count ordered pairs of neighbours to get

    Σ h(h−1) ≤ b(b−1).

Thus Cauchy–Schwarz gives

    Σ 1/(h²−h+1) ≥ a²/(b²−b+a)

on that side. The two sides together give at least two,
since with X = b²−b+a and Y = a²−a+b,

    a²/X + b²/Y − 2 = (a−b)²(a+b−1)(a+b−2)/(XY) ≥ 0.

As the sum of degrees is 2m this proves

    Σ C(h) ≤ m−1                                                 (2)

over the vertices of the component. At least one edge
occurs by uncolourability. Subtracting these credits from
the number of misses therefore leaves at least one.

For a fixed ray and direction all marks start at the same
point. At distance s from it the applicable mark count h
is the number of lengths greater than s. Integrating C(h)
in s gives exactly Φ by telescoping. Vertices of degree
one need no credit. Integrating over the circle and dividing
by two proves (1).

## 3. Full credit on trees and at one-active bases

An edge of the graph of §2 is a bridge if deleting it
increases the number of components. At a vertex of degree
h one may flag any t of its incident bridges. Replace C(h)
in the pointwise argument by

    min(h−1, t + C(h−t)).

Indeed split off min(t,h−1) flagged ends at that vertex,
each to a new degree-one vertex. Every split increases the
number of components by one. The corresponding edge was a
bridge, remains a bridge under earlier splits, and another
incidence is still present at the vertex being split.
Splitting both ends of a bridge is allowed. Apply (2) to
all resulting components. Each split has made room for
one further unit of credit, proving the formula.

An edge with just one marked end is a bridge, so every
occurrence in a one-active basis may be flagged. A marked
end opposite a private ray can likewise be flagged.
More generally, in the incidence graph of rays and required
bases, if the incidence x,B is a bridge, we can flag the
corresponding mark whenever it applies. A cycle using it
in §2 would give a closed trail of distinct incidences
containing that bridge, impossible.

For flags designated on entire marks, one can integrate
directly by sorting the lengths just as in §2. On each
interval use h and t among the marks reaching that interval.
In particular, on an acyclic component of the incidence
graph we may use **h−1** everywhere for h ≥ 1. The
corresponding Φ is the sum of all lengths except the largest.
In the shared-slot setting of 101b this improves 5/6 to 1
on such components, including when several unrelated
height multisets occur.

## 4. Linear forms of the bound

For r ≥ 2 put

    γᵣ = C(r)/(r−1) = 1/2 + r/(2(r²−r+1)).

It decreases with r. Thus, for any lengths in one direction,

    Φ ≥ γᵣ (Σ gᵢ − max gᵢ).

Indeed at each distance the right side asks for γᵣ(h−1)
when h ≥ 1. This is the strongest coefficient for that
form of the estimate from C alone, by taking all lengths
equal. Equivalently one can use the equal-length per-slot
share γᵣ(1−1/r) and subtract γᵣ times the excess of the
largest length over the mean. Without a correction no
positive coefficient on the sum can work in general, since
just one length may be nonzero.

| Multiplicity | Total C(r) | Share C(r)/r | Tree share 1−1/r | Ratio γᵣ |
|---:|---:|---:|---:|---:|
| 2 | 5/6 | 5/12 | 1/2 | 5/6 |
| 3 | 10/7 | 10/21 | 2/3 | 5/7 |
| 4 | 51/26 | 51/104 | 3/4 | 17/26 |

For example, with r = 2 and symmetric marks of lengths
g,g′ in the two bases, the credit in (1) is

    (5/6) min(g,g′) = (5/12)(g+g′−|g−g′|)

unless increased by §3. For equal lengths in a single
direction and r = 3 or 4, the table is sharp at the level
of the **abstract graph inequality** (2). Take the incidence
graph of points and lines of the projective plane over the
field of order r−1. Its vertices on either side are the
one-dimensional and two-dimensional subspaces of the
three-dimensional vector space, respectively. There are
r²−r+1 on each side, all degrees are r, and two points
determine a unique line. Equality holds in (2). This
abstract sharpness does not assert realizability by real
rays.
