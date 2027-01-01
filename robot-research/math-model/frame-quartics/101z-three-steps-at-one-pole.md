# Three successive steps at one pole

**Hand lemma for [101y §5](101y-five-bases-forced-by-an-arc.md#5-at-least-three-uses-of-u).**
Use the weak relation CD → Z of 101y. Take unit vectors A,B
with A·B = p ≥ p₀ = 0.6445 and AB → U. Make three successive
steps at U, each time using U and one of A,B or a previous
output as causes. Call the outputs V,W,X. Suppose each of V,W
occurs as a cause in some later step, allowing one final step

    LR → Y,      X ⟂ Y,

where L,R are distinct labels among A,B,V,W. Then this is
impossible.

## 1. Chains and heights

Put a = A·U and b = B·U, so ab ≥ p. Call a ray Aᵢ if it comes
from A in i steps at U, including A itself at depth zero.
Use Bⱼ in the same way. These names record origin and depth,
allowing different branches of the same depth. Each product
with U is at least that of the corresponding starting ray.

L·R is positive by 101y §1. By the symmetric test
of [101t §2](101t-four-bases-and-a-prescribed-arc.md#2-tools-for-the-weak-inequality),
the last step requires both

    T(L,R,X) ≤ 1,      (P·L)²+(P·R)²+(P·X)² ≤ 2                (1)

for every unit vector P. This version does not require any sign
assumption on X with L,R. Diagonalise the symmetric product
of L,R on X⊥. Its largest eigenvalue must be at least L·R,
so

    L·R + (L·X)(R·X) ≤ √((1−(L·X)²)(1−(R·X)²)).

When the left side is nonnegative, squaring gives T ≤ 1.
When it is negative the product of the three pair products
is negative, so the Gram determinant gives T ≤ 1 directly.
In either case 2I minus the Gram matrix is positive semidefinite,
giving (1).

All three rays in (1) cannot come from A. If so no step could
start from B, since every output feeds into the final test and
a step at U preserves the origin of its other cause. We would
then have a four-step weak obstruction on A,U at overlap a ≥ p₀.
This is excluded by
[101t §§2–4](101t-four-bases-and-a-prescribed-arc.md#2-tools-for-the-weak-inequality),
which uses just the weak inequalities through the upper bound.
The same applies to B. Interchanging starts, the three rays
are therefore Aᵢ,Aⱼ,Bₖ with i ≤ j.

Use the unit bisector P of A,U. The following bounds hold.

| Type | Lower bound for squared product with P |
|---|---:|
| A₀,A₁ | 2a/(1+a) |
| A₂ | a−0.04 |
| A₃ | a−0.17 |
| B₀ | p₀²(1+a)/(2a²) |
| B₁ | (p₀/a+0.50)²/(2+2a) |
| B₂ | (p₀/a+0.41)²/(2+2a) |

The first row follows from the bisector estimate of 101t.
The last three use Bₖ·U ≥ b ≥ p₀/a together with A·B₀ = p,
A·B₁ ≥ 0.78p > 0.50 by two steps at B, and the next estimate.

## 2. Opposite starts

For j = 2 or 3 one has

    A·Bⱼ ≥ p−cⱼ S,     S = √((1−a²)(1−b²)),
    c₂ = 0.65,      c₃ = 0.73.                              (2)

The same holds for B·Aⱼ. In particular S ≤ 1−p, giving the
last row of the table.

Indeed if S = 0 this is immediate from the slope contractions.
Otherwise the slopes of A,B at U make angle φ ≥ π/2 with

    v = cos(π−φ) = (ab−p)/S.

Turn from the initial B slope along the j steps and then to
the negative A slope. If the dot product of the A and final
slopes is negative, the j+1 cosines are nonnegative, and as
in 101y §3 the negative of that dot product is bounded above by

    S f(v)/(ab),       f(v) = cosʳ((arccos v)/r),    r = j+1.

The bound is automatic for a nonnegative dot product too.
On [0,1] we have f(v) ≤ f(0)+v, since with rt = arccos v

    f′(v) = cos^(r−1)(t) sin t / sin(rt) ≤ 1.

Thus S f(v) ≤ cⱼ S+ab−p since f(0) ≤ cⱼ. Normalising the
slopes costs a denominator of at most 1/(ab), and the lower
numerator is positive. This proves (2).

## 3. Two and three steps from A

Write q = (1−a)/a with 0 ≤ q < 0.552. A final slope from A
in j steps at U has length l times the starting length, with
0 ≤ l ≤ 1. Call the cosine of its turn from the initial slope u.
Set l = tʲ, with 0 ≤ t ≤ 1. By multiplying the step contractions
and using concavity of log cos as in 101y,

    u ≥ 2t²−1     for j = 2,
    u ≥ 4t³−3t    for j = 3 and t ≥ 1/2.

Indeed the angular turn is at most j arccos t in these ranges.
At zero length take any limiting direction satisfying the bound.
For j = 3 and t < 1/2 use only u ≥ −1.

The squared product with P is

    (2+q)(1+q l u)² / (2(1+q)(1+q(2+q)l²)).

To prove this at least a−D, drop the nonnegative square term
q² l² u² in the numerator expansion. It suffices to check

    q+2D(1+q) + 2q(2+q)(l u−(1−D(1+q))l²) ≥ 0.               (3)

For j = 2 take D = 0.04. The parenthesis is at least

    (1+D(1+q))l²−l ≥ −1/(4(1+D(1+q))).

For j = 3 take D = 0.17. With t ≥ 1/2 the parenthesis is
at least

    (3+D(1+q))t⁶−3t⁴ ≥ −4/(3+D(1+q))²,

by minimising a cubic in t². For t < 1/2 we have l < 1/8,
so even −l−l² > −9/64 gives the same lower bound.

Substitute these two bounds in (3) and clear the positive
denominators. The resulting polynomials

    2(1+D(1+q))(q+2D(1+q)) − q(2+q),
    (3+D(1+q))²(q+2D(1+q)) − 8q(2+q)

are concave on [0,0.552] for the respective values of D.
Their endpoint values exceed 0.027 and 0.23 respectively.
This proves the two remaining rows.

## 4. Using the three steps

When k = 2, at most one step comes from A, so j ≤ 1.
When k = 1, j ≤ 2 and i ≤ 1. When k = 0, either j ≤ 2,
or j = 3 and i ≤ 1, or (i,j,k) = (2,3,0). Larger k cannot
leave two distinct labels from A.

In the first case the table gives a sum greater than two
since

    (p₀+0.41a)² > 4a²(1−a),

using 4a²(1−a) ≤ 16/27. For the next three cases take the
indicated lower bounds from the table. Subtract two from their
sum and multiply by 2a²(1+a). With d = a−p₀ ≥ 0 the following
are lower bounds obtained by expansion, rounding coefficients
down.

| Cases | Lower bound |
|---|---|
| k = 1 | 0.098 + 0.24d + 4.86d² |
| k = 0, j ≤ 2 | 0.042 + 0.08d + 5.91d² |
| k = 0, j = 3, i ≤ 1 | 0.110 − 0.018d + 4.26d² |

All are strictly positive, contradicting (1).

Finally for (2,3,0) we have a single chain. The rays A₂ and
A₃ have product at least a. By (2) both products with B are
at least m = p₀−0.73S. If a ≥ 0.71 then S ≤ 1−p₀ gives
m > 0.384. If a < 0.71 then

    S² ≤ (1−a²)(1−p₀²/a²) ≤ (1−0.71²)(1−p₀²/0.71²) < 0.30²,

by monotonicity on [p₀,0.71]. Thus m > 0.425 in this range.
In either case a+2m² > 1, forcing
T(A₂,A₃,B) ≥ a²+2(1+a)m² > 1, again contrary to (1).
