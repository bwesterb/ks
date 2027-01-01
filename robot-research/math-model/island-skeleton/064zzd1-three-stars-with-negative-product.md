# Three stars with negative product

Here is the interval lemma used in [064zv](064zv-the-cycle-with-two-acute-angles.md)
and [064zz](064zz-the-cycle-forces-a-negative-product.md),
including a coplanar limit. The centres are

    A = (1,0,0),    D = (1,0,b c),    G = (b t,h,−1),
    V = 1+R c²,     R = b²,            q = 1+R t c,

with b > 0, t > c > 0, h ≥ 0. In particular q > V.
Coordinates are orthonormal. The product of the three
pairwise inner products is negative.

Measure slopes by dividing the last coordinate by the
second. This requires a nonzero second coordinate, and we
orient the ray by rescaling that coordinate to one.

**Lemma.** Take M,N > 0 with

    M N < 1,      N ≥ h,
    I_A = [−M,N],       I_D = [−M,N/V].

Suppose an independent set of prescriptions disjoint from
these three centres meets every listed basis away from them.
In each plane project the prescriptions orthogonally and
require defined slopes. Require the projected slopes at A
and D to belong to their respective intervals. At G require
the slopes in I_A and positive mutual products after rescaling.
For this positivity test one may omit projected rays already
in A⊥ or D⊥. Then the three stars can be filled keeping the
prescriptions.

## Proof

Use [064s](064s-widening-all-sectors.md). In the first two
planes the vectors of slope x have the form (−b j x,1,x)
for j = 0,c respectively. The two intervals are strictly
acute since products there are 1+x y and 1+V x y, and
M N < 1. They map into each other by projection, dividing
by V from A to D and preserving slope in reverse. They
include the common normal at zero.

From each to G the projection has slope function

    f_j(x) = ((h²+R t²−R t j)x+h)/(1+R t²+h(1+R t j)x).

The denominator is positive since h M < 1 and j < t.
The map is increasing, with determinant
R t(t−j)(1+h²+R t²). The sign of f_j(x)−x is that of

    (1+h x)(h−(1+R t j)x).

So it sends each interval into its own slope range. The
fixed slopes h and h/q are the common normals and fit
since q > V. The maps back from G to A,D are

    x,          ((t−c)x+c h)/(t V).

Both send I_A to the required interval.

Generate the sector at G by the projected prescriptions
and the images of both intervals. Its slopes stay in I_A
and hence return as required. Indeed each image is generated
by the images of the two endpoints, since all second
coordinates stay positive. For any generator Y and vector X
of either interval in plane i,

    Y·π_G X = (πᵢ Y)·X > 0

by projection back. A generator already in A⊥ or D⊥ is among
the images since its return is itself. The remaining products
are positive by hypothesis. This verifies strict acuteness in
the third plane and proves the lemma.
