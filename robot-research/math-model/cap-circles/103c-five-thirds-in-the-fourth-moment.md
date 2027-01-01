# A piecewise linear circle rule saves five thirds in the fourth moment

Let T be the total weight of required bases of finitely many distinct
real rays in dimension three. Use positive real weights. Let d be the
least weight missed by an independent selection. For a unit direction
p and a basis B of unit representatives put

    Kₚ(B) = Σ_{x in B} (p·x)⁴.

**Theorem, by hand.** At every p, with weights implicit in the sum,

    Σ_B (1−Kₚ(B)) ≥ 5d/3.                                        (1)

The inequality is strict if any required basis misses p. We can
even take d to be the least weight missed when using only rays
with (p·x)² > 1/6. Thus in an uncolourable family with unit basis
weights the upper bound T−21/16 of
[101g](../frame-quartics/101g-two-quartic-inequalities.md)
improves to **strictly below T−5/3**. No order or multiplicity
restriction is needed.

This complements the height test of
[103b](103b-opposite-heights.md). Here a ray near the equator
gets no arc at all, freeing room at high latitude. Write x
for a **squared** height below.

## 1. The rule and its cost on each basis

Measure angular half-widths in units of π. Linearly interpolate

| x | 0 | 1/6 | 1/3 | 2/3 | 5/6 | 1 |
|---:|---:|---:|---:|---:|---:|---:|
| f(x) | 0 | 0 | 1/5 | 7/10 | 5/6 | 1 |

A ray of positive width gets an open arc of half-width π f(x)
centred at its azimuth after orientation towards p. Use the
whole circle at p and omit zero widths. Section 2 proves
strict separation of the arcs on every perpendicular pair
of positive widths.

For x+y+z=1, with nonnegative terms,

    1−f(x)−f(y)−f(z) ≤ (3/5)(1−x²−y²−z²).                        (2)

Indeed the difference left minus right is convex on every piece.
A vertex of a piece has two coordinates at knots, hence all
three are multiples of 1/6. The seven sorted triples in sixths
are 006, 015, 024, 033, 114, 123, 222. The right minus left
values there are 0, 0, 1/6, 1/5, 0, 1/60, 0 respectively.

Select the arcs containing a uniform phase. Each basis is missed
with probability given by the left side of (2). The expectation
proves (1). For strictness take a basis missing p. Some ray
there has squared height at least 1/3 but below one. Enlarge
its arc by a sufficiently small positive amount, using the
finiteness and strict separation. This strictly decreases the
expected weight missed. It preserves the height restriction.

## 2. Only two inequalities for pairs

Perpendicular rays with positive widths have squared heights
x,y > 1/6 with x+y ≤ 1. Their smaller azimuthal distance is

    D(x,y) = π/2 + asin √(xy/((1−x)(1−y))).

We show π(f(x)+f(y)) < D(x,y). Order the heights so x ≤ y
and fix their sum. As the two move apart, D is nonincreasing,
and is concave in the difference by
[101g §2](../frame-quartics/101g-two-quartic-inequalities.md).
For clarity, with m=(x+y)/2 it is concave and decreasing in
w=(x−y)²/4, since for 2m<1 the derivative is

    −√(1−2m) / (2√(m²−w) ((1−m)²−w)).

At 2m=1 it is constant. On the part with y ≤ 2/3 the rule f
is convex on [1/6,2/3], so the largest width sum occurs at
the most unequal pair. On the part with y ≥ 2/3, x ≤ 1/3
and both widths are affine, so the gap is smallest at an
endpoint. It suffices to check x=1/6 or y=2/3.

**First endpoint.** At x=1/6 we need D(1/6,y)>π f(y).
This holds for y ≤ 1/2 since f(1/2)=9/20. On [1/2,2/3]
the derivative of D in y is

    √(1/6) / (2√y (1−y) √(5/6−y)) ≤ 3/√2 < 3π/2,

so it suffices to check the part y ≥ 2/3. Put y=5/(6+w²),
so 0 ≤ w ≤ √(3/2), D=π−atan w and f(y)=1/6+4/(6+w²).
Use atan w ≤ π/4+(w−1)/2. After multiplying the resulting
lower bound on D−π f(y) by 6+w² and writing u=w−1 we get

    π/12 + (7π/6−7/2)u + (7π/12−1−u/2)u² > 0.

Indeed −1 ≤ u < 1/4, the linear coefficient is between zero
and 1/6 and the final coefficient is positive.

**Second endpoint.** At y=2/3 the width sum is 1/2+6x/5.
Put x=1/(3+2w²), again 0 ≤ w ≤ √(3/2) and D=π−atan w.
Use the elementary line bound

    atan w ≤ (9+31w)/50.                                       (3)

The smallest difference of the line and atan is at
v=√(19/31), where 0.782<v<0.783. There

    atan v < 11/14 − a + a³/3 < 0.6647,
    a = 217/1783,

using atan v = π/4−atan((1−v)/(1+v)) and the first two
terms of the alternating series for atan a. The line exceeds
0.6648 there.

Use (3) and π > 157/50. With u=w−1/2 a lower bound for
(3+2w²) times the angular gap is

    3/250 − u/100 + (23−31u)u²/25 > 0.

Here −1/2 ≤ u < 0.725. Both endpoints are proved.

## 3. Other quartic forms

In the notation of 101g §4, every quartic Q with positive
semidefinite middle catalecticant satisfies

    Σ_B Σ_{x in B} Q(x) ≤ (T−5d/3) C_Q(I,I)

by positive combination of (1). Here d is the unrestricted
minimum missed weight. For a harmonic quartic H with extreme
eigenvalues λ₋,λ₊ on traceless symmetric matrices, the
weighted mean s of its basis sums therefore satisfies

    −D λ₊ ≤ s ≤ −D λ₋,       D = 3 − 25d/(2T).

Apply the preceding inequality to H−(3λ₋/2)|x|⁴ and then
to −H in the same way. The independent lower-moment bound
in 101g still applies.
