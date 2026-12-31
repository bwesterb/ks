# Two repeated rays need a fifth horizontal

**Hand theorem.** Suppose a ray v in a finite real system in
dimension three cannot be assigned zero. Impose all perpendicular
pairs and all geometric bases. Suppose that removing v and all its
neighbours leaves exactly five bases on **thirteen distinct rays**.
Then **v has at least five neighbours**.

There is **no bound on the size of the system**. With only four
neighbours the proof permits arbitrarily many bases through them.
Section 7 explains when further neighbours can also be ignored.

By [051l](051l-quadrant-switches.md) there are two repeated rays.
Their two projection groups give four neighbours of v already.
Two cases arise according as the repeated rays occur in one basis
together or in disjoint sets of bases. With only the four neighbours
the angle between the two groups would have to satisfy a **quadratic
or cubic equation** in a squared cosine. In both cases we build a
colouring. The cubic case uses reduction of a few algebraic
identities modulo two.

## 1. How the five bases sit on two pairs of axes

Take v vertical. Call its neighbours horizontal, the other rays
apart from v active, and the five bases contained in the active set
untouched. Discard active rays in no basis. They can be restored
at zero without affecting any choice. Orient an active ray upward
and represent it as (e,A)
with e a planar unit vector and A > 0 its height divided by
projection length. Write R for a positive planar quarter turn.

Both repeated rays occur twice. From 051l each lies in a different
group formed by a pair of perpendicular horizontals. In each group
the five untouched occurrences lie on four rays, one in each
quarter turn position, with a repetition in one of them. Every
untouched basis has one member of each of these two groups.

Suppose there are only the four horizontals. The five other
occurrences in the untouched bases are distinct rays with no
horizontal neighbour, each a group by itself. Use the order
modulo 90° in [051o §1](051o-thirteen-orders.md). This uses
only the elementary sweep there. In this circular order there
are two blocks of five. Choose the first block so that the gap
to the second contains the smaller number p of the other five
occurrences. Thus 0 ≤ p ≤ 2. Allow infinitesimal rotations of
the singleton groups for this ordering as in 051o.

Let E be the planar unit vector of the repeated member of the
first group. The two groups are

    Xᵢ = (Rⁱ E, Aᵢ),         Yⱼ = (Rʲ F, Bⱼ),        i,j modulo 4,

where F makes angle δ with E, 0 < δ < 90°. Take E = (1,0) and put

    S = sin δ,       C = cos δ,       D = C/S,
    W = S²,          L = C².

The first block in the order is X₀,X₁,X₂,X₃,X₀. By (1) of 051o
the second starts with Y₁₊ₚ, advancing one quarter turn per slot.
The repeated rays are X₀ and Y₁₊ₚ.

In an untouched basis with Xᵢ, the other primary member is
Yᵢ₊₁ or Yᵢ₊₂. Only these give a negative planar dot product.
The third member has residue strictly between those of the two
groups in the second case, and in the complementary gap in the
first. Indeed the three positive turns around any projected
untouched basis exceed 90° each and sum to 360°. Their excesses
sum to 90°, so the cyclic order in the basis agrees with the
residue order. Thus the two forms are

    inner     Xᵢ, Iᵢ, Yᵢ₊₂       Aᵢ Bᵢ₊₂ = C,
    outer     Xᵢ, Yᵢ₊₁, Oᵢ       Aᵢ Bᵢ₊₁ = S.                     (1)

Here Iᵢ has azimuth (i+1)90°+ξᵢ for 0 < ξᵢ < δ, and Oᵢ has
azimuth (i+2)90°+ηᵢ for δ < ηᵢ < 90°. If p = 0 every basis
would be outer, giving two bases sharing X₀ and Y₁, impossible.

The first p singleton slots after the X block start in quadrant 1
and advance one quadrant at a time. The remaining 5−p after the Y
block start in quadrant p+2. The strict locations relative to X
and Y in their own bases ensure that the small rotations used for
ordering do not change the gap of any such ray. We obtain

| p | Inner members in order | Outer members in order | Repeated members |
|---:|:---|:---|:---|
| 1 | I₀ | O₁, O₂, O₃, O₀ | X₀ and Y₂, together |
| 2 | I₀, I₁ | O₂, O₃, O₀ | X₀ and Y₃, apart |

## 2. Three new perpendicularities and their angles

The five singleton groups all move. Each of the two primary
groups also moves, with the extra occurrence on its repeated
ray. There are no further groups. By
[051n §4](051n-winding-number.md) the cycle through the moving
groups visits them in positive residue order with distinct
residues. In particular **successive entries in either the
inner or outer column of the table are perpendicular**. These
are three perpendicularities in each case.

For a direct proof of just this step, take two consecutive
singleton entries in a column. They are consecutive in the
order of adding four in 051o. In ordinary azimuth order call
them x and y, with three intervening occurrences. Just before
a quadrant loses x, and just after it gains y, the respective
four occurrences are selected by two sector colourings with v
zero. Between the two events no other group changes, since all
groups occur in the word. Use the earlier selection at x and
the later one at y, keeping all other groups fixed. The resulting
selection meets all five bases if x,y are compatible, because
the only change is the addition of y to a selection with four
occurrences. Thus x and y must be perpendicular.

Write the planar slope of an active ray (e,A) as b = e/A,
so the ray is spanned by (b,1). Two such rays are perpendicular
exactly when their slopes have dot product −1. From (1),

    b(Iᵢ) = Rⁱ (−Aᵢ,   D(Aᵢ+1/Aᵢ)),
    b(Oᵢ) = Rⁱ (−Aᵢ, −(Aᵢ+1/Aᵢ)/D).                              (2)

These formulas follow by taking dot products with the two
primary slopes. Taking the dot product at successive indices
in (2) gives

    Oᵢ ⟂ Oᵢ₊₁     ⇒     Aᵢ/Aᵢ₊₁ − Aᵢ₊₁/Aᵢ = D,
    Iᵢ ⟂ Iᵢ₊₁     ⇒     Aᵢ₊₁/Aᵢ − Aᵢ/Aᵢ₊₁ = 1/D.                   (3)

Let K > 1 satisfy K−1/K = D and put U = K². The outer
perpendicularities force the indicated ratios to be K.
Write A = A₀ and a = A².

### The repeated rays occur together

Here A₁ = K³ A, A₂ = U A, A₃ = K A. The two bases at Y₂ give
A₁/A₀ = S/C, hence D K³ = 1. Substitution gives

    U²−U−1 = 0,       W = U/2,       L = 1/(2U²).                  (4)

### The repeated rays occur apart

Here A₂ = U A, A₃ = K A. At Y₃ we obtain A₁/A₂ = C/S,
hence A₁ = U D A. By the inner perpendicularity in (3),
M = U D satisfies M−1/M = 1/D. Thus M²−1 = U, giving

    U³−2U²−1 = 0,     W = U/(U²−U+1),      L = 1−W.                (5)

In both cases all primary heights are determined by U and A.
In particular B₀ = S/(K A).

## 3. Completing a choice using only two lines

Give v zero and choose one horizontal from each pair. The two
**unselected** horizontals specify two planar lines perpendicular
to them, with unit directions u and w chosen so q = u·w > 0.
Call these lines active. Slopes on them are compatible with
the selected horizontals. All five third members Iᵢ,Oᵢ are
also compatible, since they have no horizontal neighbour.

Choose roots meeting the five untouched bases from among these
compatible options. The remaining bases to hit have an unselected
horizontal and two active rays. Their slopes form a binary pair
b, −b/|b|² on one of the active lines. Use the projection argument
of [024c](../single-centre/024c-conway-kochen-rigidity.md).
Starting at the roots, project repeatedly onto either active
line when the result is an option in an actual binary pair.
If no two reached slopes, including the roots, have dot product
−1, select them all. For each binary pair still unhit take its
shorter option, breaking a tie arbitrarily. A conflict with a
reached slope would have put the opposite option in the reached
set by projection. Two short options cannot conflict unless
opposite unit vectors, which belong to the same pair. This
finishes the colouring.

In all our choices at most one root is off the two lines. Its
two projections have the same sign. This lets us label every
root positive or negative. Projections preserve the sign because
q > 0. Only roots of opposite signs can cause a conflict.

For such a pair, one root lies on an active line, say in unit
direction u with absolute slope length P. Write H and J for
the absolute components of the other slope along u and w. A
conflict requires, for some integer m ≥ 0,

    P H q²ᵐ = 1        or        P J q²ᵐ⁺¹ = 1.                    (6)

Indeed move all projections onto the second root using symmetry
of orthogonal projection. Erase consecutive repetitions of the
same projection and any initial projection redundant against u.
What remains alternates between the lines, each change giving
factor q. This includes the unprojected comparison. For two roots
on the same line the possibilities reduce to their length product
times q²ᵐ, and for different lines to the product times q²ᵐ⁺¹.

## 4. Together, the quadratic case

Use u = E, w = F, q = C. This activates the even indices in
both groups. Try the two root selections

    R₁ = X₀, X₂, Y₀, O₁,
    R₂ = X₂, Y₀, Y₂, O₀.

By §1 each meets all five bases. In R₁ only X₂ is negative.
In R₂ only Y₀ is positive. For example, putting
Hᵢ = (Aᵢ+1/Aᵢ)/D, the slopes of O₁ and O₀ are
(H₁,−A₁) and (−A,−H₀), with components on F equal to
S/A₁ and −(A+W/A)/C respectively.

In either selection X₂ versus Y₀ contributes at most
C/(K S) < 1 in (6). The remaining possibilities are below.
Each entry must be **multiplied by Lᵐ** to give the left side
of (6). Only one column is needed for two roots on one line.

| Selection | Pair | Even | Odd |
|:---|:---|---:|---:|
| R₁ | X₂, X₀ | 1/(U a) | |
| R₁ | X₂, O₁ | U²+1/(U a) | L/(U a) |
| R₂ | Y₀, Y₂ | U²a/W | |
| R₂ | Y₀, O₀ | U²(1+a/W) | U²La/W |

For example the second row uses P = 1/(U A), H = H₁,
J = S/A₁, and the last uses P = K A/S, H = (A+W/A)/C,
J = A. Substitute D = 1/K³ and (4).

If R₁ fails then a = 1/U or a ≤ 2L/U. In the entry with
a constant summand, m must be at least one, and

    a = Lᵐ / (U(1−U² Lᵐ)) ≤ 2L/U

because U²L = 1/2. If R₂ fails then a = W/U² = 1/(2U)
or a ≥ W. Indeed the constant-summand entry requires
m ≥ 1 and a = W(1/(U² Lᵐ)−1) ≥ W. But

    2L/U < 1/(2U) < 1/U < W.

Thus at least one choice extends, as required.

## 5. Apart, the cubic case

Put d = U−1 = K D. First use u = E, w = R³F = (S,−C),
so q = S. Try

    R₃ = X₀, Y₃, O₃.

These meet all five bases since each of the first two occurs
twice. The slope of O₃ is (−H₃,A₃), again with
Hᵢ = (Aᵢ+1/Aᵢ)/D. It alone is negative. The positive slope
lengths are 1/A and U A/S. Its absolute components on u and w
are H₃ and S H₃+C A₃. Thus (6) requires one of the following
entries times Wᵐ to equal one.

| Pair | Even | Odd |
|:---|---:|---:|
| X₀, O₃ | (U+1/a)/d | (U+W/a)/d |
| Y₃, O₃ | U(1+Ua/W)/d | U(1+Ua)/d |

Next use u = E, w = F and q = C. Take

    R₄ = X₀, X₂, Y₀, I₁.

Here X₀ hits the inner and outer bases at index zero. The other
three choices hit the other three bases. The negative roots are
X₂ and I₁. The slope of I₁ is (−P,−A₁) with P = D(A₁+1/A₁),
so its absolute components are P and C P+S A₁. The pair X₂,Y₀
gives at most C/(K S) = d/U < 1. Substituting A₁ = U D A gives
the remaining entries, now to be multiplied by Lᵐ.

| Pair | Even | Odd |
|:---|---:|---:|
| X₀, X₂ | 1/(U a) | |
| X₀, I₁ | d²+1/(U a) | d²+L/(U a) |
| Y₀, I₁ | d/U+U d a/W | d/U+U d L a/W |

## 6. The two tables are incompatible

Suppose R₃ fails. The first table gives, with e = 0 or 1 for
the even or odd column respectively,

    a = Wᵐ⁺ᵉ / (d−U Wᵐ)
    or
    a = W¹⁻ᵉ (d−U Wᵐ) / (U² Wᵐ).                                 (7)

These are expressions in U. The polynomial U³−2U²−1 is
irreducible over the rationals by the rational root test.
Thus any polynomial identity in U with integer coefficients
can be reduced by taking U = 1 modulo two. Indeed division
by the monic cubic leaves zero remainder and the cubic vanishes
at 1 modulo two.

Under this reduction d goes to zero, W = U/(U²−U+1) goes to
one, and L goes to zero. The denominators and numerators in (7)
all reduce to one. Hence a reduces to one. Equivalently, clear
these denominators before reducing any equation below.

In the R₄ table, the last row becomes zero even before
multiplication by Lᵐ. The second row could give one only with
m = 0 in the even column. That entry is strictly above one over
the reals since U > 2. Thus failure of R₄ requires the first
row with m = 0, or

    a = 1/U.

Substitution back into the R₃ table requires either 2U Wᵏ = d
or U(1+W) Wᵏ = d for a nonnegative integer k. Here k = m except
in the second row of the even column, where k = m−1 and m = 0
is immediately impossible.

Both requirements are impossible. The cubic gives
2.20 < U < 2.21 by substitution and monotonicity above two,
and (5) gives W = (U−1)/2. Hence

    2U W³ < d < U(1+W) W².

Each coefficient lies between U(1+W) and 2U, so no integer
power works. At least one of R₃ and R₄ extends. This proves
the theorem.

## 7. A stronger condition on the additional horizontals

The two primary pairs of horizontals cannot be accompanied only
by groups of the following kinds.

1. An unpaired horizontal h with no active neighbour in the
   untouched bases.
2. An unpaired h with just one such neighbour x, where every
   base at h contains x.
3. A pair h,h′ where h has no active neighbour in the untouched
   bases and h′ has no base except the one through v.

Indeed keep v, the four primary horizontals, the five bases and
every base with one primary horizontal. This is an induced
subsystem on these rays. The only possible obstruction to the
description would be another kind of base on the retained rays.
An all-active one is already in the five, and no new horizontal
can occur. The subsystem must allow v zero by the theorem. To
restore each dropped group, give zero to its active rays outside
the five bases. In types 1 and 3 select h. In type 2 select h
exactly when x is unselected. These assignments respect every
edge since an active ray has at most one horizontal neighbour.

In particular for **five neighbours** the remaining horizontal
h must have one neighbour x in an untouched basis and a basis
through h missing x. The bound of one occurrence follows from
051l. This costs a further horizontal and two distinct active
rays outside the core of v, the four primary horizontals and
the thirteen untouched rays.
