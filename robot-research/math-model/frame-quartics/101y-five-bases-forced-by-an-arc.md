# Five bases forced by a prescribed arc

**Theorem.** Prescribe a finite set S of real rays in dimension
three on one closed arc of a projective line. Let its width be
less than π/2 and let p be the cosine of that width. Suppose the
prescription cannot be extended to an independent selection
meeting five required bases. Assume that after selecting S, some
unmet basis has at most one available member. Then

    p ≤ p₅ = 0.644579640580586… .

Here p₅ is the exact five-base constant for two prescribed rays
from [101w](101w-sharp-five-base-overlap.md). Equality requires
both endpoints of the arc to belong to S and the same unique
17-ray obstruction on the endpoints and five bases. Conversely
that example works even with just the endpoints prescribed.

**Method.** The reduction from an arc to its two endpoints in
the upper bound is by hand. The equality argument additionally uses
the enclosure of 101w. Moving an output until a weak inequality
is tight works whenever that output is used at most twice. For an
output used three or four times the few remaining steps almost
all use one common pole, giving a contradiction by angular bounds.

The other possible start has two or three choices in **every**
unmet basis. Its analysis requires separate arguments.

## 1. Weak inequalities

Take p ≥ p₅ and write A,B for the endpoints, with A·B = p,
using oriented unit vectors. A singleton arc can be enlarged a
little while keeping p > p₅. Require 0 < p < 1 below.

After each selection discard the bases it meets and forbid all
perpendiculars. Take sole available choices while possible. If
at most four unmet bases remain and each has at least two
available rays then
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice)
finishes the selection. By
[101t](101t-four-bases-and-a-prescribed-arc.md), a failure cannot
already use four bases. Hence it must consist of four successive
forced slots U,V,W,X followed by a blocked basis. Read the slot
of this last basis blocked by X as Y. We have X ⟂ Y.

Each of U,V,W,X,Y has two earlier causes forbidding its other
slots, including causes from S. As in 101t §1 use

    L(C,D;Z) = (C·Z)(D·Z) − C·D,         C·D > 0.

Write CD → Z for the **weak** condition L(C,D;Z) ≥ 0, and
K(C,D) for the corresponding output disk. Orient Z towards its
two causes. Expansion in a forcing basis gives equality in L.
Replace two causes from S by A,B as in
[101s §1](101s-three-bases-and-a-prescribed-arc.md#1-the-endpoint-inequality).
Replace a single cause from S by A or B, keeping L nonnegative
by linearity. Thus U has causes A,B. Each other output uses a
pair of distinct labels among A,B,U,V,W preceding it, with
neither final output used as a cause. Each of U,V,W occurs at
least once as a cause. An unused one could have been omitted
from the actual derivation, contradicting 101t.

We justify positivity of the pair products needed in these rules.
In fact this holds for any such weak system for p ≥ p₀ = 0.6445.
After exchanging endpoints if necessary, V has causes A,B or
A,U. The first four vectors A,B,U,V have all pair products
**greater than 1/2**. A member of K(C,D) has products at least
C·D with each cause. Two members of K(A,B) have product at
least (3p−1)/(1+p) by 101t §2. For V in K(A,U) the remaining
product B·V is at least 0.78p by §3. Therefore W has positive
product with all four. Indeed if W in K(C,D) could be
perpendicular to a third one E, the symmetric test of 101t §2
would give

    T(C,D,E) = x²+y²+z²+2xyz ≤ 1

for the three pair products x,y,z. This is impossible when
all three exceed 1/2. Positivity throughout K(C,D) follows by
connectedness and the signs at C. These arguments apply
successively, so the endpoint replacements above always use
positive products.

## 2. Turning weak steps into equalities

Suppose each of U,V,W occurs in at most two later pairs of
causes. In order U,V,W, move the output inside its current
disk K(C,D) until reaching its boundary. In the slope coordinates
of 101t §2 each use as a cause requires only a linear half-plane
inequality, since rescaling the moving vector by a positive
number preserves the sign of L. The homogeneous half-planes of
allowed displacements have a common nonzero direction. Thus from any interior
point one can move in that direction to the boundary preserving
both constraints. All required positive cause products continue
to hold by §1.

Finally hold Y fixed and move X on the projective line
perpendicular to Y until its own L is zero. This is possible
by continuity since L is negative at any point perpendicular
to one of its causes. Do the same for Y with X fixed. The
resulting equalities give an actual obstruction on the two
endpoints by projection, as in 101w §1. Hence p ≤ p₅.

This argument only changes the necessary equations. It does
not assume any extra perpendicularities or repeated slots
persist under the moves.

## 3. Estimates for a common pole

It remains to exclude three or four uses of an output.
Throughout §§3–5 only p ≥ p₀ is needed.

At a unit pole H use slopes S in H⊥ to write rays as H+S,
suppressing normalisation. A weak step with H as one cause
takes the other slope S to some slope Z satisfying
|Z|² ≤ S·Z. Each step contracts by a factor at most the cosine
of its turn. The product of cosines of r turns in [0,π/2)
of total at least θ is at most cosʳ(θ/r), by concavity of
log cos. Adding zero turns is permitted.

**Two steps.** If the starting unit ray C has product t ≥ p₀
with H and two steps at H give D, then

    C·D ≥ 0.78t,       (C·D)(H·D) ≥ 0.7t.                      (1)

Indeed the final slope has length l times the initial length
with 0 ≤ l ≤ 1. The turn from the initial slope has cosine
at least 2l−1 as in 101t §4. Put s = 1/t²−1 < 1.41. Then

    (C·D)/t ≥ (1+s l(2l−1))/√(1+s l²).

For the first bound use √(1+s l²) ≤ 1+s l²/2 and
0.22+s(1.61l²−l) ≥ 0.22−1.41/6.44 > 0. For the second use
H·D = 1/√(1+s l²) and 0.3+s(1.3l²−l) > 0.

**Products of slopes.** If H is in K(A,B), put a = A·H and
b = B·H. The slopes of A,B have nonpositive dot product,
and the product of their lengths is at most 1/p−1 by
ab ≥ p and [101t §2](101t-four-bases-and-a-prescribed-arc.md#2-tools-for-the-weak-inequality).
So chains at H starting respectively at A,B can never produce
perpendicular rays.

More generally, for starts C,D at H let x = H·C, y = H·D,
z = C·D all be positive. Suppose two chains from these starts
end at perpendicular outputs. Use representatives oriented towards
H and put

    w = xy,     S = √((1−x²)(1−y²)).

Neither initial slope is zero. If the total number of steps
is at most r−1, join the chains by turning between the first
final slope and the negative of the second, as in 101w §2.
For φ the angle between the initial slopes this gives

    w ≤ S cosʳ((π−φ)/r),       S cos φ = z−w.

* At r = 3 and w ≥ 0.32 this implies
  (2+z)w+z²/3+z³/(27w) ≤ 1 by 101w (3)–(4) and x²+y² ≥ 2w.
  Indeed S/w < 8. This is impossible when z ≥ p₀ by
  substitution at the lower endpoints and monotonicity.
* At r = 4 use the half-angle formula twice, then S ≤ 1−w,
  to obtain

      5w ≤ 1+√(2(1−w)(1−z))+(1−z)/2.

  Direct squaring excludes w ≥ 0.37 with z ≥ p₀ and excludes
  w ≥ 0.32 with z ≥ 0.85.

**A sum estimate.** Suppose CD → Z and R is unit. Then

    ((C+D)·R)² ≤ 2(1+(Z·R)²).                               (2)

The projections of C,D onto Z⊥ have nonpositive dot product.
Writing t = (C·Z)²+(D·Z)² and h = |R·Z|, the absolute value
of the product on the left before squaring is at most
h√(2t)+√(1−h²)√(2−t). Cauchy–Schwarz gives (2).

## 4. Three uses of V

If V occurs three times, W,X,Y all use V as a cause. Thus the
last outputs arise by chains at pole V starting from A,B,U,
with at most three steps in total if W is used just once.
If both last outputs use W, they both belong to K(V,W).
Such outputs are compatible since V·W > 1/2 by the products
among A,B,U,V. For identical starts with at most three total
steps, the r = 4 estimate is impossible since the squared
starting slope length is less than 3 and cos⁴(π/4) = 1/4.

Suppose first V is in K(A,B). Distinct starts A,B are excluded
by the product of slopes. For A,U or B,U take A,U by symmetry
and put x = A·V, y = U·V. Then y ≥ (3p−1)/(1+p) > 0.567.
If x ≥ 0.66 then xy > 0.37. Otherwise take P the unit bisector
of A,B. We have

    P·V ≥ (x+p/x)/√(2+2p) > 0.9,     P·U ≥ √(2p/(1+p)) > 0.885.

The first lower bound is increasing in p and decreasing in x
in the indicated range. Thus y ≥ 0.9·0.885−√(0.19(1−0.885²))
exceeds 0.59. Again xy > 0.37, impossible at r = 4.

Now V is in K(A,U), up to exchange of A,B. Starts A,U are
excluded by the product of slopes. For starts B,A use (1)
with pole A and chain B,U,V to obtain w ≥ 0.7p > 0.37.
For starts B,U put a = A·U. We have

    w = (B·V)(U·V) ≥ 0.78p a,        z = B·U ≥ p/a.

If a ≥ 0.74 this gives w > 0.37. If a < 0.74 this gives
w > 0.32 and z > 0.85. Both are impossible.

## 5. At least three uses of U

If V is a direct output from A,B then exchange U,V and use
§4. Thus we may assume V in K(A,U). Write a = U·A, b = U·B,
so ab ≥ p.

If all four subsequent outputs use U then both chains at U
start from A or B. Opposite starts are excluded by §3. With
identical starts each chain has at most three steps. Hence

    1 ≤ (1/p²−1) cos⁷(π/7) < 1

would be necessary. For example π/7 > 0.44 and the cosine
is below 0.91 there.

Suppose precisely one of W,X,Y omits U. If this is X or Y
then V,W and the other final output are all steps at U.
This case is ruled out by the hand lemma
[101z](101z-three-steps-at-one-pole.md).

So W omits U. If W is a direct output from A,B then order the
first three outputs as W,U,V and apply §4. Otherwise W comes
from A,V or B,V. Set h = U·W.

**W from A,V.** By (1) at A, h ≥ 0.78a.

**W from B,V.** Write v = U·V ≥ a. By (2),

    h² ≥ (b+v)²/2−1 ≥ 2p−1.

In both cases h > 1/2. At least one of X,Y uses W, and if
both do, they are compatible since h > 1/3. Write Z for
the other start at U, among A,B,V. Apply the r = 3 estimate
of §3 with w = h(U·Z), z = W·Z.

For W from A,V and Z = B we have w ≥ 0.78ab > 1/2, impossible
since S ≤ 1−w. For Z = A or V, w ≥ 0.78a² > 0.32 and z ≥ a.

For W from B,V and Z = B or V, write t = U·Z. As bv ≥ p,

    w² ≥ (t²+p₀)²/2−t² ≥ p₀²((1+p₀)²/2−1),

using t ≥ p₀ and p₀²+p₀ > 1. Thus w > 0.382, while
z ≥ B·V ≥ 0.78p > 0.50. Already (2+z)w+z²/3 > 1.

Finally when W comes from B,V and Z = A, put r = v/a ≥ 1.
Now A·V ≥ 1/r by the step giving V. Twice using (2) gives

    w² ≥ (r a²+p₀)²/2−a² ≥ p₀²((1+r p₀)²/2−1),
    z² ≥ (p₀+1/r)²/2−1.

The first right side is again increasing in a² before the
substitution a = p₀. These strict lower bounds follow by
substitution at the ends of the indicated ranges.

| r | w | z |
|---|---:|---:|
| [1,1.08] | 0.382 | 0.48 |
| [1.08,1.20] | 0.426 | 0.30 |
| [1.20,1.24] | 0.487 | 0.22 |
| [1.24,∞) | 0.50 | 0 |

Each row violates (2+z)w+z²/3 ≤ 1. This exhausts the cases
of three or four uses.

## 6. Equality for the original arc

At p₅ only §2 applies. Its endpoint obstruction has exactly
eleven additional perpendicular pairs by 101w. The five weak
steps after being made exact use all eleven of these pairs,
two per output and one final perpendicularity. Indeed all slots
are then distinct and the terminals lie outside the five bases.

First, the direct output U must already be on the boundary.
At most one of the outputs can have two later uses, since in
the unique geometry just one slot has two additional neighbours.
This is the slot W in the notation of 101w, and its basis has
only one terminal contact, so it cannot be U. If U were interior
its at most one half-plane would give infinitely many choices on
the boundary. All can be completed by §2. This contradicts
uniqueness since only finitely many relabellings are possible,
and an orthogonal map fixing two distinct nonperpendicular rays
has finitely many choices.

With U fixed, the same argument applies to V,W whenever they
have at most one later use. For two uses there are still at
least two boundary choices from an interior point. Indeed the
two homogeneous half-planes of allowed displacements either
contain a sector or contain a common line.

There cannot be two different endpoint completions with the
same U and the same labels of causes. To see this use the
labelling of 101w. The only output with two later uses must
be its W, since the two perpendicularities cannot both go
to a forbidden slot. More explicitly a slot forbidden in a weak
step receives just one cause edge, and it has no outgoing edge.
The basis of this W distinguishes endpoint A from B by its
terminal contact. It also distinguishes the two direct bases,
since its only nonterminal incoming edge comes from the direct
basis at U of 101w. The other direct basis is then fixed as
well. In each direct basis the output is fixed by the two
terminal edges. Thus the current U corresponds to one specific
nonplanar direct output. An orthogonal map fixing A,B and this
output acts trivially on rays. The only remaining two bases in
101w are distinguished by a terminal edge, and every slot is
determined by its incidences. This proves the claimed rigidity
with labels. It also rules out interior X or Y, since on the
projective line used in §2 a strict positive and a strict
negative of L give at least two distinct zeroes.

We now have equality in every original weak step. For a direct
output this requires the actual two prescribed causes to be A,B,
as in 101s §1. For a step using just one endpoint and a cause C,
a different prescribed ray would force equality for both endpoints
by linearity. The projections of A,B onto the output's perpendicular
plane would then both be perpendicular to the nonzero projection
of C. This is impossible since every output lies outside the plane
of A,B. For this last fact the interval enclosure of 101w §5
also checks that **every** nonterminal slot has absolute normal
component greater than 0.08. The prescribed endpoints alone
therefore suffice, as claimed.
