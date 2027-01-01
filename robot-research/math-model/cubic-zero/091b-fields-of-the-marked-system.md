# Rigidity and every field of placement for the ten-basis example

Use the labelled configuration in
[091](091-ten-bases-forcing-zero.md), including X. Assume only
that the rays are distinct and the required perpendicularities
hold. Even the pair (16,21) can be omitted from the requirements.

**Hand theorem.** The configuration is unique up to an orthogonal
transformation. Its squared cosines generate

    K = ℚ(x),                  x³ − x − 4 = 0,    x > 0.

A real field L admits a homogeneous placement in L³ **if and
only if** it contains K and x is the sum of two squares in L.
The latter condition fails for K itself. Every number field
of placement has degree divisible by six. Two degree-six fields
work whose intersection is exactly K. So even this rigid graph
has no least real field of placement under inclusion.

The distinction concerns ordinary Cartesian coordinates with
the standard Euclidean dot product. Unit representatives are
unnecessary for a placement.

## 1. Three scalar parameters

Use 0,2,8 as the coordinate axes. The common state X lies in
each of the four planes of the pairs 01, 23, 45, 67, because
it is perpendicular to 18,19,20,21 respectively. All coordinates
of X are nonzero. A vanishing first or second coordinate makes
it equal to 1 or 3. A vanishing third makes 1 equal to 2.
Change signs and write X = (a,b,1) with a,b positive. Then

    1 = (0,b,1),     3 = (a,0,1),     9 = (−q,1,−b).

Here and below equations between labels and vectors are projective.
The last expression follows from 9 perpendicular to 1 and distinct
from 0. Take the successive common perpendiculars to obtain

    13 = (1,q,0),       14 = (q,−1,0),
    15 = (bq,−b,−1−q²), 10 = (1+b²,q,−bq),
    16 = (1,q,−a),      17 = (a,aq,1+q²).

For example 13 is normal to 8,9 and 16 is normal to 3,14.
Now use 3 perpendicular to 15 and 10 perpendicular to 17.
They give

    abq = 1+q²,            1+b²+q² = b²q².

In particular q > 0. Writing Y = b² we get

    Y > 1,         q² = (Y+1)/(Y−1),       a = 2bq/(Y+1).           (1)

## 2. A single cubic

Since 6 is perpendicular to 2 and distinct from 0,8, write
6 = (1,0,u) with u finite and nonzero. By 7 perpendicular
to 6,9 and 4 perpendicular to 1,6,

    7 = (u,uq−b,−1),             4 = (bu,1,−b).

The determinant of X,6,7 vanishes. After cancelling u this gives

    (aq−b)u = q+ab,          u = (3Y+1)/(bq(3−Y)).                 (2)

The positive right hand side of the first equality ensures that
aq−b is nonzero, so Y differs from 3.

Ray 5 is the projection of X onto the perpendicular plane of 4.
Multiply the projection by D = 1+Y(1+u²), the squared length
of the displayed vector for 4. The first two coordinates become
a(1+Y), b(D−au). Perpendicularity to 14 gives

    b(D−au) = qa(1+Y).

Substitute (1) and (2). The residual factors as

    0 = Yu² − au − (3−Y)(1+Y)/(Y−1)
      = (Y²+2Y+5)(Y³−Y−4) / ((Y−3)²(Y−1)(Y+1)).

Consequently Y is the unique positive root x. All parameters
are determined. In particular b = √x. The remaining rays 11
and 12 are the common normals of 3,5 and of 3,11 respectively.
The four horizontal rays are fixed by their pairs. The table
in 091 realises the constraints, completing the rigidity proof.

## 3. Coordinates over a real field

In the coordinates of 091 every ray has a representative

    (c, z d, e),              c,d,e ∈ K,     z = √x.

For rows of the opposite parity multiply by z. Their dot products
are in K in these representatives, hence so are all squared cosines.
The squared cosine of 1,2 equals x/(x+1), proving exact generation.
Any field L of placement therefore contains K.

For sufficiency let x = A²+B² with A,B in L. Apply the linear
map with columns

    (A,0,B),           (0,z,0),            (−B,0,A).

It is orthogonal up to a common scale. The displayed representatives
map to L³ since z² = x.

For necessity take representatives of 0,2,8 in L³ with positive
squared lengths d₀,d₂,d₈. They are an orthogonal basis over L.
On writing rays 1 and 3 in that basis, the ratios of their two
nonzero coordinates belong to L. Up to signs these ratios are

    z √(d₈/d₂),          x √(d₈/d₀).

Thus by rescaling the three vectors over L we can arrange the
squared lengths d,xd,d with d = d₈. Their determinant squared
is xd³, so xd is a square in L. The second vector can now be
made a unit vector over L. A reflection over L sends it to the
second coordinate vector, using their difference as normal if
they differ. The first vector is thereby in a coordinate plane,
with squared length d. Multiplying it by √(xd)/d gives a sum
of two squares equal to x.

## 4. The obstruction at 2

If x were a sum of two squares in K, clearing denominators would
give

    A(x)² + B(x)² = D² x

for integer polynomials A,B and a nonzero integer D. The polynomial
difference is divisible over the integers by the monic minimal
polynomial f(X) = X³−X−4. Write D = 2ᵉ d with d odd.

There is an integer r congruent to −4 modulo 16 with f(r) divisible
by 2^(2e+4). Indeed start with −4 and lift a root modulo 2ⁱ by
choosing r or r+2ⁱ modulo 2ⁱ⁺¹. The derivative is odd. Evaluation
at r gives

    A(r)² + B(r)² ≡ D² r   (mod 2^(2e+4)).

The right hand side has exact valuation 2e+2 with odd part 3
modulo 4. Each time the sum of two squares is divisible by four,
both integers are even. Dividing by four a total of e+1 times
leaves two squares summing to 3 modulo 4, impossible.

More generally, suppose x = A²+B² in a finite real extension
L/K of degree m. The element A+iB has product x with its
conjugate. Its multiplication matrix in an L/K basis has entries
in K(i). Taking determinants of this matrix
and its conjugate shows that xᵐ is a sum of two squares in K.
If m is odd we can divide by the square xᵐ⁻¹, already excluded.
Thus m is even.

Finally K(√x) works, as does K(√(x−1/4)), since 1/4 is a
rational square. They are distinct quadratic extensions. Indeed
the norms to ℚ of x and x−1/4 are 4 and 271/64 respectively,
by evaluating f. Neither 271/64 nor 271/256 is a rational
square. Thus x−1/4 and its quotient by x are nonsquares in K.
The two successful fields intersect in the unsuccessful K.
