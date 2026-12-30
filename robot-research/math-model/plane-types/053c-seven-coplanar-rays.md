# Two real geometries and one type on seven coplanar rays

Use the irredundant requirement of [053](053-coplanar-clauses.md).
We have k marked rays S in a plane. Each can be the sole selected
member of S in a colouring, but S cannot be all zero. Count every
perpendicular pair and basis of n distinct real rays in dimension
three.

**Theorem, computer-assisted.** For k = 7 the minimum is **24**.
There is just **one** orthogonality graph at equality, with exactly
**two** geometries up to rotation and relabelling preserving the
marking. Their fields of squared cosines have degree **ten**, each
a quadratic extension of the same quintic field. The system admits
147 colourings giving 92 distinct strings on S. Every pair of marked
rays admits all four strings.

In particular the full type, even together with the graph, need
not specify the angles of the marked rays. For k ≥ 8 we also obtain
n ≥ k+18.

## 1. The unique necessary graph

[053b](053b-five-coplanar-rays.md) gives n ≥ k+17 for k ≥ 6.
At equality all seventeen remaining rays are active relative to
the normal v of S and form a minimal contradiction when S is zero.
Keep all their triangles. Delete dispensable pair requirements
then dispensable extra edges as in
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
For every marked ray h there must still be a pair completed by h.
Otherwise its singleton colouring gives a transversal satisfying all
retained requirements. Thus there are at least k pairs.

Of the 1,386 representatives in 030c, 63 use seven or more pairs.
The depth-34 interval test leaves just one. It has seven pairs, so
k ≤ 7, and all their completions are distinct. Label the pole 24,
and mark the rays 17 through 23. The necessary relations are

    bases   (2i,2i+1,17+i) for 0 ≤ i ≤ 6,
            (0,2,4)   (1,6,8)   (3,10,14)   (5,14,15)   (7,15,16)
    pairs   (1,12)   (8,11)   (9,16)   (10,13)
    pole    24 perpendicular to 17,…,23.

At this stage additional perpendicularities are allowed. The
calculation below rules them out and proves existence.

## 2. Two parameters for the first part

Take 0,1,17 as the standard orthogonal frame. By scaling and
reflecting we can arrange

    v = (1,y,0),      2 = (0,1,x),      x,y > 0.

Write X = x² and Y = y². Change to **orthogonal coordinates of
squared lengths 1,Y,XY**, so now v = (1,1,0) and 2 = (0,1,1).
All vectors below are projective in these coordinates.

If i,j are paired, their plane contains v. Hence either one
determines the other by projecting v onto its perpendicular plane.
The projection is nonzero as v differs from each active ray.
Write

    A = (1+X)³,    B = XY+2X+2,    C = A²+XYB².

The following operations force the coordinates in the table.
Complete 0,2 to the basis with 4. Use the partners of 2 and 4.
Take 14 perpendicular to 3,5 and complete the two bases at 14.
Use the partner of 10. Now 8 is perpendicular to 1,11, giving 6
and the two partners 7,9.

     4 = (0,−X,1)
     3 = (1+X,X,−1)                 5 = (1+X,1,1)
    14 = (XY,−2X,1−X)
    10 = (X(1+X)Y, 1−X²+XY, B)
    15 = (−Y(1+X), 1−X²−XY, 2X+Y+2) = (u,s,t)
    11 = (−A, −X(X²+XY+4X+3), B)
     8 = (XYB,0,A)                 6 = (A,0,−B)
     7 = (XYB²,C,AB)               9 = (A²,C,−AB).

The relation 7 ⟂ 15 is the first equation below, after dividing
by Y. Since 16 is perpendicular to 7,15 and 9, the three must be
coplanar. Their determinant in the order 7,9,15 divided by C is
the second equation.

    p = XB²u + Cs + XABt = 0,
    q = AB(s−2u) + (XYB²−A²)t = 0.

These conditions already fix X and Y.

## 3. The quintic

View p and q as polynomials of degree at most four in Y, with
degrees at most eight and seven in X. The Sylvester determinant
in Y is

    −2 X¹³ (X+1)²³ (4X+1) P(X),
    P(X) = 26X⁵ + 556X⁴ + 1110X³ − 1267X² − 598X − 95.

Here and below [seven.py](seven.py) checks the polynomial arithmetic.
The determinant identity needs only 61 integer evaluations because
its degree is at most 60. The checker uses columns p,Yp,…,Y³p and
q,Yq,…,Y³q evaluated at Y = 0,…,7, so the determinant is multiplied
by the Vandermonde factor 0!1!⋯7!.

There is one positive root of P by the single sign change. It is
simple. Modulo 29 the polynomial has no linear or quadratic divisor,
proving irreducibility. Thus X is determined and has degree five.
There cannot be two different common roots Y there. Their evaluation
vectors would give nullity at least two in the coefficient matrix,
so every cofactor and hence the derivative of the determinant
would vanish. In fact substitution modulo P verifies

    Y = (−188851338X⁴ − 3941093958X³ − 5811744990X²
         + 13908356156X + 797044574) / 2782473335.

The root is between 1.08720 and 1.08721 by signs. Substituting
the lower endpoint gives a value of Y between 1.335 and 1.340.
The derivative of the displayed expression has absolute value
below 100 on [1,1.1] by summing absolute values. In particular
1.33 < Y < 1.35.

## 4. A genuinely quadratic choice at the last pair

Ray 12 is perpendicular to 1, so it has coordinates (1,0,w).
The first component cannot vanish since 17 is already present.
Ray 13 is its partner, obtained by projecting v perpendicular to
12. The relation 10 ⟂ 13 becomes

    a w² + b w + c = 0,
    a = (1+X+XY)XY,      b = −X(XY+2X+2),      c = 1−X²+XY.

Indeed use (1+XYw²)v−(1,0,w) for 13 in the scaled coordinates.
The bounds above give a > 0 and D = b²−4ac > 0. In K = ℚ(X)
the determinant of multiplication by D in the power basis is

    Norm(D) = 317343859841433600 / 371293.

The reduced denominator is 13⁵. A square in K would have square
norm. Thus the two choices of w are distinct real roots conjugate
over K. The checker now works in the field K(√D), with 12 given
by (2a,0,−b+√D). Use common perpendiculars to obtain 16 from
7,15 and 23 from 12,v, followed by 13 from 12,23 and the remaining
marked rays from their pairs.

Checking all 300 unordered pairs of rays including the pole proves
distinctness and exactly the graph in §1. The checks are field
equalities and inequalities of the form z ≠ 0, so they hold also
for the other root. The coordinates are all forced by X,Y,w.
Degree refinement starting with the three classes of active rays,
marked rays and the pole separates every label in three iterations.
Thus the two placements cannot coincide under relabelling. The
direction of 23 differs as well, since v is outside the plane
of all possible rays 12, making projection along v injective on
that plane.

The field of squared cosines **without the pole** contains X by
c(1,2) = 1/(1+X), hence also Y. It contains w² by
c(0,12) = 1/(1+XYw²), and then w by b ≠ 0 and the quadratic.
Conversely all coordinates and the metric are defined over K(w).
This proves degree ten.

## 5. Reproduction

Run `python3 -B seven.py` with assertions enabled for the algebra,
graph and type. Standard Python suffices. For the finite reduction
in §1 first reproduce 030c and give its order-17 log to

    python3 -B seven.py /tmp/ks-ctx17

Several logs in order can be supplied instead. The last step
requires a C++17 compiler. The type count uses the same code as
053 after removing the auxiliary pole. It checks the missing zero
string, all seven singletons, all projections to pairs, and the
two totals.
