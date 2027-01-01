# The other five-base cases

**Reduction for [101w](101w-sharp-five-base-overlap.md).** Prescribe
two distinct real rays A,B with unit representatives satisfying
p = A·B ≥ 0.644. If no independent selection containing both
meets five given bases, those bases realise the forced list
`01-01-02-14-345` up to relabelling and exchange of the rays.

The proof is computer-assisted. Run the following in this
directory with assertions enabled.

```
python3 -B check_fifth_cases.py
g++ -std=c++20 -O3 check_fifth_intervals.cpp -o check5
./check5
```

## 1. Generation and projection certificates

Use the cases and generator of
[027g](../zero-arcs/027g-five-contexts.md). To recall the reason
for completeness, select A,B, then repeatedly select any sole
available member of an unmet triple. Availability excludes
perpendiculars to selections. At most four remaining triples,
each with at least two available members, are covered by
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice).
An obstruction using at most four triples contradicts
[101t](101t-four-bases-and-a-prescribed-arc.md).

Thus either four forced steps lead to a blocked triple, or all
five triples have at least two choices initially. In the first
case the generator gives 100 lists of causes up to relabelling.
Equivalences preserve the slot perpendicularities even if the
choice of forced slot changes. In the second case the available
members form pairs or full triples. Identify coincident available
rays and retain a minimal set of additional perpendicularities
preventing every independent transversal. This gives 24 patterns
and 131 assignments of A,B as sources of the pairs by 027g.
A source lies in the span of its pair since it forbids the
missing third member. A source cannot be an available vertex,
as each triple is unmet.

The [projection checker](check_fifth_cases.py) regenerates all
231 cases from [five.py](../zero-arcs/five.py). It checks the
labels in [five.txt](../zero-arcs/five.txt) and reuses the
certificates of 219 cases, lowering their target to 0.644.
The exceptional forced list goes to 101w. Another five cases
use [new coefficients](fifth_cases.txt), described below. The
remaining six labels, pair orders and edge sets are checked
against the hypotheses of §§2–3.

The certificate argument is 027g §3. Given V₀ = A, V₁ = B and
sometimes V₂, take Qᵢⱼ to be the projection of Vᵢ onto vertex j.
Projector sums on full triples and on pairs of the corresponding
source express linear equations. Add multiples of the vanishing
quadratic expressions in 027g to

    0.644(‖V₀‖²+‖V₁‖²) − 2 V₀·V₁.

Positive definiteness on the solutions of the linear equations
implies p < 0.644. All checks are by integer elimination, using
the same ordering, units 10⁻⁹ and final length-difference
coefficient as 027g.

For the five new certificates impose the full projector sum on
**every triangle** of the edge set. This adds the triangle
0,2,4 in `9_00111` and `18_0110`. Use three test vectors in
`22_0011`, `22_0110` and `23_001`. Set V₂ = Q₀₀ and impose
Q₂₀ = V₂ and Q₂ⱼ = 0 for each neighbour of 0, as in 027g.
In these cases 0,1 is a pair of source A. Therefore at every
neighbour j of 1 impose also Q₂ⱼ = Q₀ⱼ, since V₀−V₂ = Q₀₁
is perpendicular to j.

## 2. Four patterns with the same initial links

Write each vertex by a digit, using a for vertex 10 in an edge.
The contexts are 01, 23, 45, 67, 89 except that the last
context in 21 is the full triple 89a. Read source words in
pair order, with 0 for A and 1 for B. The four patterns have
the mandatory extra perpendicularities

    02, 04, 16, 27, 35.

The remaining required edges are in the table. Throughout,
T(P,Q,R) denotes the necessary inequality for three rays to
forbid distinct members of a triple,

    t²+x²+y²+2txy ≤ 1

for the three signed pair products t,x,y. This holds regardless
of signs. Indeed in that triple's coordinates write the rays
as (i,j,0), (k,0,l), (0,m,n). The difference between the right
and left sides is (ilm−jkn)².

Use an orthonormal frame e,f,n with e = 0 and f = 2.
Name the rays 1 and 3 respectively X and Y. Signs can be
chosen so that

    X = r f+s n,         Y = c e+d n,       s > 0,
    A = a e+b X,         B = u f+v Y,       a,b,u,v > 0,
    4 = Z f+z n,         7 = W e+w n,       Z,W ≥ 0.

Here and below each vector is unit. The nonzero source
coefficients follow from the source being distinct from every
vertex. Also X differs from f and Y from e. Choose the signs
of e,X,f,Y separately using the two source decompositions and
the sign of n using X.

| Case | Other edges | Necessary test from last context |
|---|---|---|
| `11_01100` | 18, 39 | T(A,X,Y) |
| `12_01100` | 18, 49 | T(A,X,4) |
| `15_01100` | 48, 79 | T(A,4,7) |
| `21_0110` | 18, 49, 7a | T(X,4,7) |

By the pair 45 with source B and Y perpendicular to 5,

    v = B·Y = (B·4)(Y·4) = (u Z+v d z)d z.

Likewise b = (a W+b s w)s w by pair 67. Since Y differs from 4
and X from 7, the denominators below are positive. Thus Z,W are
positive too, z has the sign of d and w > 0. We obtain

    v/u = d z Z/(1−d² z²),       b/a = s w W/(1−s² w²).     (1)

The same two pairs require T(B,e,Y) and T(A,f,X). Thus

    v²+c²+3v²c² ≤ 1,           b²+r²+3b²r² ≤ 1.

In particular v|c| ≤ 1/3 and b|r| ≤ 1/3 by the arithmetic
and geometric mean inequality. Now b > 1/3. Otherwise, writing
q = |B·e| = v|c| ≤ 1/3, one gets

    p ≤ q√(1−b²)+b√(1−q²) ≤ 4√2/9

by monotonicity on the indicated square. The same proof gives
v > 1/3. The first inequality also implies b ≥ p−v|c|,
and likewise v ≥ p−b|r|.

Test |r|, |c|, W, Z in [0,1] with all eight choices of signs
of r,c,d. Bound b,v by (1) and the preceding paragraph. The
overlap and the only other products needed for the table are

    p = a v c+b u r+b v s d,
    t = X·Y = s d,   h = X·4 = r Z+s z,   k = X·7 = s w,
    m = 4·7 = z w,   A·Y = a c+b t,       A·4 = b h,
    A·7 = a W+b k.

## 3. Two orientations of pattern 13

For `13_01001` and `13_01011` the pairs are 01, 23, 45, 67, 89
and extra edges are 02, 04, 16, 18, 27, 39, 58. Now take
e = 0, f = 1, with a normal n. Write

    A = a e+b f,      C = 2 = c f+d n,      V = 8 = r e+v n,

with a,b,d,v positive. Put z = C·V = d v. Then 0 < z < 1
by distinctness. Pair 45 with source A gives T(A,e,V), or

    a²+r²+3a²r² ≤ 1.                                          (2)

The common source B of 23 and 89 makes rays 3 and 9 the lines
of its projections perpendicular to C,V respectively. Since
3 and 9 are perpendicular, writing x = B·C, y = B·V gives

    x²+y²−zxy = 1.

Expand B in the orthogonal basis C+V, C−V, C×V. If the
coefficients are i,j,k then the last equation, homogenised
using ‖B‖², reads

    (1−z²)(z(i²−j²)−k²) = 0.

Thus i is nonzero and B is proportional to

    B₀ = C+V+l(C−V)+k′(C×V),   −1 ≤ l ≤ 1,    k′² = z(1−l²).

Use e,f,n as the oriented frame for the cross product. Then

    g = e·B₀ = r(1−l)+k′c v,
    h = f·B₀ = c(1+l)+k′d r,
    X = C·B₀ = 1+z+l(1−z),
    N = ‖B₀‖² = 2(1+z)+2(1−z)l²+k′²(1−z²).

In both cases 0.644² N ≤ (a|g|+b|h|)². The final test uses
the source of pair 67. When this is A, T(A,f,C) reads

    b²+c²+3b²c² ≤ 1.

When it is B, T(B,f,C) reads

    (h+c X)² ≤ d²(N−X²).

These tests permit c,r to be replaced by their absolute values,
trying both signs of k′. Indeed flipping either c or r and
simultaneously flipping k′ just flips the sign of h or g
respectively. This leaves every test unchanged. Test a, |r|,
|c| and (1+l)/2 in the unit cube with (2) and these conditions.

## 4. Checking the boxes

The [interval checker](check_fifth_intervals.cpp) uses closed
intervals at scale 2²⁸, rounding outwards. Products use 128-bit
integers. Floating point guesses for square roots and
normalisation are corrected by exact squared comparisons.
For example to bound b in (1), put

    D = W²+r²w²,      H = s w W,      b = H/√(D²+H²).

The last function increases with H and decreases with D in the
nonnegative quadrant. The interval calculation uses the two
extreme corners and allows the entire range at a zero
denominator. Similarly for v. Keep extra intervals for b,v and
intersect them with the updated bounds on every call.

Each pattern remains active until one of its necessary
inequalities fails throughout a box. If any remains, split one
coordinate at the integer midpoint and test both closed
children. In §2 split the widest interval with the four main
coordinates weighted by four compared with b,v. In §3 alternate
cyclically. Running out of precision aborts the check.

| Test | Sign mask | Boxes visited | Maximum depth |
|---|---:|---:|---:|
| §2 | 0 | 828743 | 33 |
| | 1 | 20421 | 23 |
| | 2 | 11133 | 20 |
| | 3 | 1549 | 17 |
| | 4 | 11899 | 18 |
| | 5 | 113 | 8 |
| | 6 | 57 | 7 |
| | 7 | 1 | 0 |
| §3 | 0 | 25763 | 26 |
| | 1 | 2765 | 19 |

All 902444 boxes close or split into closed descendants. In
§2 the mask marks negative r,c,d with bits 0,1,2. In §3 it
marks negative k′. This finishes the reduction.
