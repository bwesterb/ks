# A rational pentagon can force the face diagonals

A rational ray has a nonzero representative in ℚ³ in the given
orthonormal coordinates. Call an angle **rational** when it is a
rational multiple of π. In particular this is a stronger condition
than having rational squared cosine.

**Theorem, by hand.** Two rational nonaxial rays in **different
coordinate planes** have rational mutual angle only when both are
face diagonals. Their angle is then 60°. Equivalently, if x,a,b,y
is a path of perpendicularities on rational rays, a,b have rational
unit representatives, and x,y are off the axes of the a,b frame,
a rational angle between x,y forces

    cos²(x,b) = cos²(a,y) = 1/2,       cos²(x,y) = 1/4.

Thus one rational turn opposite a unit edge supplies both starting
marks of [049j](../fields/049j-two-forced-halves.md). The common
perpendicular to x,y is a body diagonal. There is no assumption
on the sizes of the primitive integer representatives.

For a **pentagon** of distinct rational rays, let tᵢ be the
squared cosine of the two neighbours at position i. If at least
two of these angles are rational, the only rows, up to dihedral
symmetry, are

| Squared cosines in order | Squarefree norms in order |
|---|---|
| 1/4, 1/3, 1/2, 1/2, 1/3 | 3, 2, 1, 1, 2 |
| 1/9, 1/4, 2/3, 2/3, 1/4 | 2, 3, 2, 2, 3 |

In particular a pentagon cannot have exactly one rational angle
opposite a pair of unit rays. Both rows occur twelve times in
[Conway–Kochen](../../experiments/local-minimality/ck31.txt).
Of its other 46 pentagons, 32 have just one rational angle and
14 have none. The [check](rational_pentagons.py) is only for
these example counts.

## 1. Two equations for rational slopes

Use representatives (x,0,1) and (0,y,1), with x,y nonzero
rationals. The squared cosine is the reciprocal of

    (1+x²)(1+y²).

If the angle is rational, twice the cosine of its double is a
rational algebraic integer in [−2,2]. Thus the squared cosine is
1/4, 1/2 or 3/4. The value 3/4 is impossible since a sum of two
rational squares has even order at three.

If the squared cosine is 1/2, then (1−x⁴) = (1+x²)²y².
Put t = −x² and take Y = |x(1+x²)y|. This gives
Y² = t(t²−1). The legs (1−t²)/Y and 2|t|/Y form a right triangle
with rational sides and area one. Here |t| < 1. Recall the short
descent ruling this out. On clearing denominators take an integer
right triangle of square area with smallest hypotenuse. It is
primitive and has legs 2mn, m²−n² with m > n coprime of opposite
parity. The factors m,n,m+n,m−n of its area are pairwise coprime,
so are squares u²,v²,r²,s² respectively. Both r,s are odd, and
r²−s² = 2v² forces v even. Now (r+s)/2 and (r−s)/2 are integer
legs with smaller hypotenuse u and area (v/2)².

The value 1/4 gives

    (1+x²)(1+y²) = 4.

Again put t = −x² and Y = |x(1+x²)y|. We get a point on

    Y² = t(t−1)(t+3).                                             (1)

The next section proves the only nonzero solutions of (1)
with |t| a rational square have t = ±1. Thus x² = y² = 1.

## 2. A small descent on (1)

For a reduced rational a/b with b positive put H(a/b) = max(|a|,b).
Suppose a solution with |t| a nonzero square and t ≠ ±1 exists.
Choose one of minimum height H. Since |t| is a square the only
possibilities through height eight are ±1, ±4, ±1/4. Direct
substitution gives **H > 8**.

First find another point (X,Y₁) on (1) with X a positive square,
X > 1 and H(X) ≤ 4H². For positive t use t itself. For negative
t intersect the cubic with the lines from (t,Y) to (−1,±2).
The two third abscissae are

    X = (−t²−6t+3 ± 4Y)/(t+1)².

Indeed the line of slope m gives a cubic with roots t,−1 and
m²−t−1. The product of its roots is the squared intercept,
so both new X are squares. Neither is zero since

    (−t²−6t+3)² − 16Y² = (t+1)²(t−3)².

Neither is one since (t²+4t−1)²−4Y² = (t+1)⁴. Hence X > 1
by the sign in (1). Choose the smaller numerator. Write t=a/b.
The integer b²Y exists since its square is ab(a−b)(a+3b).
After multiplying through by b² the denominator is (a+b)²
and the numerator is at most the geometric mean |(a+b)(a−3b)|
of the two numerators. Since a < 0, both bounds are at most 4H².

Write X = q² and put u = 2(X+1+Y₁/q). This is positive since
(X+1)²−(Y₁/q)² = 4, and

    u²−4u+16 = 4uX,       u(u²−4u+16) = (2qu)².

**u is a square.** Every odd prime has even order in u. For
positive order use the constant 16 in the second factor and
for negative order the leading term u². Otherwise we would
have u = 2m²/n² with m,n coprime integers. Then

    2m⁴ − 4m²n² + 8n⁴

is a square. For odd m it is two modulo four. For even m it
is eight modulo sixteen. Both are impossible.

Now take a root z of z²+(2−u)z−3 = 0. Both roots are rational
since the discriminant u²−4u+16 is a square. Their product is
−3, so we may choose one whose reduced numerator is prime to
three. Then

    z(z−1)(z+3) = z²u,       X = (z²+3)² / (4z(z−1)(z+3)).        (2)

The second equality follows from u = z+2−3/z. Write z = c/d
in lowest terms. The first equality makes cd(c−d)(c+3d) a
square. Both |c| and d are squares by coprimality with the other
factors. Also z ≠ ±1 by (2) and X > 1.

In the second equality (2) the numerator (c²+3d²)² and denominator
4cd(c−d)(c+3d) have no odd common prime. Only three could divide
both and 3 does not divide c. If c,d are both odd, c²+3d² is
four modulo eight. Otherwise it is odd. Hence the common factor
is at most 16. In particular

    H(z)⁴ ≤ 16 H(X) ≤ 64 H².

This contradicts minimality since H > 8. This proves §1 using
only rational substitutions and descent.

## 3. Reading the pentagon

No nonconsecutive pair is perpendicular by the common-normal
rule. At each pivot the square class of tan² of the turn is
the square class of the squared length of that pivot, by
[081 §1](081-five-norm-classes.md). Thus rational turns occur
only at unit labels (1/2) and label 3 (1/4 or 3/4). A ray
of label 3 has all coordinates odd in primitive representatives.
It cannot be perpendicular to another such ray or to a unit
label by parity.

Use [005](../pentagon-cuts/005-pentagon-convex-hull.md),

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂),             tᵢ + tᵢ₊₂ < 1.

Two consecutive rational turns therefore have values 1/2,1/2.
Two nonconsecutive rational turns have values 1/4,1/2 or
1/4,1/4. In all three cases substitution gives the two displayed
rows. Conversely, for a rational turn opposite an edge of unit
labels, complete that edge to a rational orthonormal frame.
The other two neighbours of the pivot lie in different coordinate
planes and are nonaxial. Apply §1 to obtain the first row.

These rows determine the pentagon up to orthogonal transformations,
by the reconstruction in 005. The first is also obtained by taking
two axes, one diagonal in each of their planes and the common
perpendicular. In a KS placement with rational squared cosines
one can first rotate to rational representatives as in
[049i](../fields/049i-rational-placements.md).
