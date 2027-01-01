# Allowing six independent intervals of sources at the sharp bound

**Theorem, computer-assisted.** Use the six pair contexts

    01, 23, 45, 67, 89, ab       (a = 10, b = 11),

with perpendicularities within each pair and also

    02, 06, 14, 18, 25, 39, 3a, 7b.

These are the contacts of
[088j](../selection-diameter/088j-sharp-six-base-overlap.md).
For two unit vectors A,B of positive overlap p, put E(t) = (1−t)A+t B.
Assume each pair spans some E(t), with

* t in [0,1/6] for the first three pairs,
* t in [5/6,1] for the last three.

Allow **six independent choices** of t in those intervals.
Then p ≤ p₆ = 0.7380412831437814… with the exact constant of 088j.
Equality forces the same unique configuration as there, and every
t is its respective endpoint 0 or 1.

The proof gives a way to turn an exact matrix certificate with
fixed sources into one valid for intervals. The multipliers that
control perturbations can be found with one three-by-three linear
system per source. Only their signs and the size of the intervals
need to be checked.

## 1. Restoring six projections

Use two poles X₀ = A, X₁ = B and let Yᵢⱼ denote the projection
of Xᵢ to slot j. Take the 20 vector variables of 088j §4 and
append six variables Rₖ, indexed from zero. For pair k with slots
i,j and assigned pole a, the first slot's projection of Xₐ was
eliminated as Xₐ−Yₐⱼ in 088j. Use instead

    Yₐᵢ = Xₐ − Yₐⱼ − Rₖ.

The two omitted projections for this pair are

    Rₖ,        Sₖ = X₁₋ₐ − Y₁₋ₐ,ᵢ − Y₁₋ₐ,ⱼ .

In any actual placement both are along the normal of the pair.
By the source interval, some convex combination of Rₖ and
5Rₖ+Sₖ is zero up to positive scaling of the two terms. Thus

    Rₖ·Yₐᵢ = Rₖ·Yₐⱼ = 0,          Rₖ·(5Rₖ+Sₖ) ≤ 0.             (1)

This is the interval argument of
[101za §4](101za-the-five-base-arc-bound.md#4-allowing-an-interval-of-sources).

Use the same form as in 088j, with all 105 weights unchanged,
now on 26 vector variables. In particular it starts with

    p₆ (|X₀|²+|X₁|²) − 2X₀·X₁.

The added terms still vanish for every placement. Denote by N
the symmetric matrix of twice the form, evaluated one coordinate
at a time. Its leading 20 by 20 block is the old matrix M.
Write C for the exact 20 by 3 matrix of projections and poles
at the placement of 088j. Append six zero rows to give D. The
first 20 rows of ND vanish since MC = 0.

## 2. Cancelling the other rows

For each k let w be row 20+k of ND. Solve

    aₖ Yₐᵢ + bₖ Yₐⱼ + cₖ Sₖ = −w

at the exact placement D. These three vectors are nonzero and
mutually perpendicular. Now add to the original form

    Rₖ · (aₖ Yₐᵢ + bₖ Yₐⱼ + cₖ (5Rₖ+Sₖ)).

For twice the form the matrix change from adding a product of
linear forms u·v is uvᵀ+vuᵀ. Since Rₖ is zero on D, this changes
only row 20+k of ND, cancelling w. All six changes together give
a corrected matrix N′ with N′D = 0.

The [checker](check_six_lift.py) uses the interval box of 088j.
It verifies the leading block directly and encloses the 18
correction coefficients by interval elimination. In particular

    1000 cₖ > 1429, 925, 1202, 752, 1085, 1084

respectively. It also checks the principal matrix of N′ remaining
after deleting rows and columns 10,12,19 is positive definite
by the same diagonal rounding as 088j. These three rows of D
are independent, so N′ is positive semidefinite with kernel
exactly the column space of D.

In general the number 5 here may be replaced by any positive
constant h, giving a source interval of parameter width 1/(1+h).
The correction coefficients do not change, since the appended
rows of D are zero. When all cₖ are strictly positive the
definiteness check must succeed for sufficiently large h.
Indeed the leading 17 by 17 block after deletion is fixed
positive definite. Its Schur complement gains twice h times
the positive diagonal of the cₖ, with all other terms fixed.

## 3. Concluding

On a placement the total form is nonnegative by the matrix
test and is at most 2(p₆−p) by (1). At equality all coordinates
of the placement variables are in the kernel. Thus every Rₖ
vanishes, since D has zeroes in these six rows. We have recovered
the exact endpoint problem. The rigidity proof in 088j §§5–6
now applies, even allowing zero projections at the outset.
The other omitted projection Sₖ is nonzero for every k in the
unique placement. This forces the actual source parameters.

The checker also confirms (A·v)(B·v) > 0 for each of the
twelve pair slots v in this placement. Hence no interior
prescription can block an additional slot.

## Replay

From this directory use Python 3.10+ and assertions enabled.

    python3 -B ../selection-diameter/six_extreme.py
    python3 -B check_six_lift.py

The second command regenerates the root enclosure, checks the
leading block and gives 23 positive pivots and the six positive
source coefficients.
