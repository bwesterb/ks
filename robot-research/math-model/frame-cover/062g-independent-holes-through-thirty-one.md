# Three independent holes through order 31

**Theorem, using computer-assisted constants.** Every family of
at most 31 distinct real rays in dimension three has a proper
four-colouring with one colour used at most three times.
Equivalently it admits a proper three-labelling with at most
three holes, all mutually nonperpendicular. No coverage
assumption is needed.

This extends [062f](062f-three-independent-holes.md) by one
ray. The same proof gives the conclusion at **any order with
at most 77 perpendicular pairs**. For 31 rays the difficulty
is at 78 and 79 pairs. A useful additional fact is that, when
three holes are really necessary, the three conflicting edges
of a suitable labelling form a matching and **any** of its
eight endpoint triples can be deleted to get a proper
three-labelling, by 062f §4. Independence is only asserted
for at least one choice.

## 1. The only troublesome configuration

Use a uniform random orthogonal frame and label every ray
by its largest absolute coordinate index. Ignore ties of
probability zero. Call an edge a conflict if it joins two
perpendicular rays of the same label. By
[062c §3](062c-three-neighbours.md) each edge has conflict
probability at most 0.05018771. No triangle consists entirely
of conflicts, by summing the squares in one column of its
orthogonal matrix.

With at most three conflicts one can erase an independent
set of at most three rays to make the labelling proper,
with one possible exception by [062f §2](062f-three-independent-holes.md).
The three conflicts then form a matching

    fg, xy, hj,

with x perpendicular to both f,g, and y perpendicular to
both h,j. Call this a bridge. The two bases xfg and yhj are
disjoint. We will use two facts.

* The probability of these three specified conflicts is at
  most **0.000289**, uniformly in the placement.
* Let d and r at a ray be its degree and the number of
  geometric bases through it. If these are the only three
  conflicts, a change of one label suffices to allow
  independent erasures unless **d−r ≥ 4 at both x and y**.

Here is the geometry for both statements. Put the common
largest index of x and y last. Choose signs and order the
other two coordinates so that representatives are

    x = (p,q,1),      y = (−u,−v,1),      pu + qv = 1,

with p,q,u,v in (0,1). The two terms must have the indicated
signs for perpendicularity. Take the common largest index of
f,g to be first, as it cannot be last. Then

    f = (1,A,−B),       g = (1,−C,D)

after interchanging them, with A,B,C,D in (0,1). The last
two coordinates must have opposite signs between f,g,
and neither ray can have three positive coordinates.
Perpendicularity gives

    B = p+qA,      D = qC−p,      1 = AC+BD < (1−p)/q + q−p.

Thus q > p and q > 1/2 since p+q > 1. Also

    p < (q²−q+1)/(q+1) ≤ 1/2.

Applying this argument at y, the common largest index of
h,j is its smallest coordinate index. It must again be first.
Otherwise p and v are both below 1/2, contradicting pu+qv = 1.
Consequently u < 1/2 and q,v > 3/4. The common normal of
x,y, proportional to

    (q+v, −p−u, qu−pv),

also has first index largest.

## 2. Changing a label

Suppose the three conflicts above are the only ones. If at x
there is at most one neighbour of label 2, change x from
label 3 to label 2. At worst this replaces xy by xz for
a single z with label 2. The ray z cannot be adjacent to
either f or g, since an edge in a basis has a unique common
perpendicular. Nor can z be adjacent to both h and j, whose
common perpendicular is y. Erase z and an available one
of h,j. That ray cannot be adjacent to both f and g since
their common perpendicular is x. Erase an available one of
f,g too. This gives independent holes. With no new conflict
there are just two erasures to arrange.

Among the neighbours of x there are r disjoint pairs of
mates and d−2r other rays. Only the pair fg can have a
conflict, and neither of its members has label 2. The slot
occupied by y, either by itself or in a pair with the common
normal of x,y, also contributes no label 2. Thus at most
d−r−2 neighbours can have that label. Interchange x,y to
obtain the second fact of §1.

## 3. How many bridges can matter

Let m be the number of edges. Count potential bridges at
which both endpoints of xy satisfy d−r ≥ 4, regardless of
labels. Write K for this number. For m ≤ 77 we have K ≤ 300.
Indeed there are at most 25 bases since each uses three
distinct edges. Two disjoint bases have at most one contact.
Two with a common end would force a common ray. For two
contacts with no common end, two rows of the transition
matrix have zeros in different columns. Their orthogonality
forces another zero, again giving a common ray.

Now take 31 rays, padding if necessary. By
[104d](../projective-incidences/104d-seventy-five-on-thirty.md)
there are at most 79 edges. If m ≥ 78, every degree is at
least three, by deleting a ray and using the 75-edge bound
at order 30. Put

    e(d) = 11(d−5)(d−6) − 10[d=4] − 20[d=3].

Then 104d gives Σ e(d) ≤ 26720−336m. In particular d ≤ 12.

On an edge xy outside triangles there are at most rₓrᵧ
possible choices of the two bases. On a triangle edge
there are at most (rₓ−1)(rᵧ−1). Drop the edges at ineligible
vertices and use twice the product at most the sum of the
two squares. Summing at the eligible vertices gives

    2K ≤ Σ [2r(r−1)² + (d−2r)r²].

For d ≥ 4 the bracket is nondecreasing in r. Use
r ≤ min(⌊d/2⌋,d−4) there and count zero at d = 3. The
resulting bounds b(d) are as follows.

| d | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| b(d) | 0 | 0 | 3 | 12 | 33 | 72 | 88 | 160 | 185 | 300 |
| e(d) | 46 | 12 | 0 | 0 | 22 | 66 | 132 | 220 | 330 | 462 |

In each column b(d) ≤ 3+9(d−5)+7e(d)/11. Therefore

    2K ≤ 93 + 9(2m−155) + 7(26720−336m)/11.

Allow K ≤ 214 at m = 78 and K ≤ 116 at m = 79.

Count one for every conflict, then one more for each of
the K bridges on which all three indicated edges conflict.
No independence assumption is needed. The expected sum
is bounded above by

    0.05018771 m + 0.000289 K.

It is below four at (m,K) = (77,300), (78,214) and (79,116),
reaching at most **3.99835309**. Choose a frame with sum at
most three. If there are three conflicts in a bridge then
§2 allows the change of label. In every case the independent
erasures follow. It remains to prove the probability bound.

## 4. A single bridge

Use unit representatives of the rays in this calculation.
Write R² = 1+p²+q² and W² = 1+u²+v². We can start by
sorting the absolute coordinates of x increasingly and
making them positive. The order found in §1 is necessary
for the event, so no extra factor for a choice of indices
is needed. The density of p,q is 12/(πR³) by the area
element dp dq/R³ and the 48 signed permutations on the
sphere.

In x⊥ the ray y is uniform on a projective circle of length
π. On the allowed arc its angular speed in u, with
v = (1−pu)/q, is R/(qW²) by differentiating the displayed
representative of y in §1. We need 0 < p,u < 1/2 and
1−pu < q < 1. Put q = 1−wpu. The joint mass element is

    12 pu / (π² q R² W²)  dp du dw,        0 < w < 1.

Fix x,y. In x⊥ use the unit vector Y = (u,v,−1)/W along
y and the unit common normal N with positive first
coordinate. Write

    W N = (a,−b,c) = (q+v,−p−u,qu−pv)/R.

Let t be the tangent of the smaller angle of y to f,g.
Thus 0 ≤ t ≤ 1 and t is fixed by the original family.
There are two orientations of the pair in this plane,
each with conditional probability 1/2. For the pair

    Y + tN,     N − tY,

largest index 1 requires

    u+ta > 1−tc,                a−tu > b+tv.

In the second comparison a−tu is positive since a ≥ 1 and
u < 1/2. Consequently t belongs to (L,U), where

    L = R(1−u) / [q(1+u)+v(1−p)],
    U = (q+v−p−u) / [R(u+v)].

For Y−tN and N+tY we need ta−u > v+tb and a+tu > t−c.
This time u−ta cannot exceed v+tb since u < v.
The necessary interval for t is (1/U,1/L).
At t = 1 the two descriptions represent the same pair
and are given their usual half weights.

For the other basis use its analogous tangent s and
interchange (p,q) with (u,v). The two choices of orientation
are independent. Indeed conditional on the images of two
unoriented perpendicular rays, a uniform orthogonal frame
gives independent signs on them and their normal. The two
choices use the sign of that normal relative to y and
relative to x. The tangents t,s can be arbitrary fixed
numbers. We must bound the integral uniformly over both.

## 5. Certifying the integral

[gap_bridge.cpp](gap_bridge.cpp) divides each of p,u,w into
n = 256 equal intervals in its range. Each cell has volume
1/(4n³). The code uses integer endpoints in units of 2⁻¹⁸.
For q the lower endpoint uses all three upper endpoints.
For v = (1−pu)/(1−wpu) the lower endpoint uses the upper
p,u and the lower w. Reverse the choices for upper bounds.
These functions are monotone in each variable as indicated.
Round outwards.

Use the lower endpoints for R and W, correcting square
roots by exact comparisons. Bound L below and U above
using the endpoints of every factor in the displayed
fractions, reversing for reciprocals. The two orientations
therefore each give an enclosing interval at each end
of the bridge. Divide [0,1] into 1024 bins, assigning 1
to the final bin. Take every bin from the one containing
the lower bound through the one containing the upper bound,
clipping to the unit interval. Each combination of signs
gives a rectangle in the table for t,s.

For each such rectangle add to all its bins the upper bound
on pu/(q R² W²), rounded up in units of 2⁻³². Four corner
updates and two-dimensional prefix sums do this with a
constant number of operations per rectangle. The maximum
table entry, converted back from integer units, is multiplied
by 12/(16π²n³). The factor 16 includes both cell volume
and the four equally probable sign choices. Use π² > 9.86.

All intermediate expressions fit signed 64-bit integers
except those explicitly widened to 128 bits. With D = 2¹⁸,
the endpoint divisions for v have numerator at most
nD³+nD². The widened mass numerator before rounding is at
most 2³²D⁵/4, and the denominator is below 6D⁵. Each mass
is at most 2³², so the sum of all rectangle weights is at
most 4n³·2³² = 2⁵⁸, allowing for the signed intermediate
prefix sums as well. The final division uses 128-bit
integers.

Run with assertions and a C++20 compiler supporting signed
128-bit integers.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-062g.XXXXXXXX")
c++ -O3 -std=c++20 gap_bridge.cpp -o "$w/bridge"
"$w/bridge"
~~~

The upper bound is 28,892 in units of 10⁻⁸. A run with
undefined-behaviour checks enabled gave the same result.
