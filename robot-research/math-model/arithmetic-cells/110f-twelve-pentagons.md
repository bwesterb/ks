# Exactly twelve pentagons at simultaneous powers of three and five

Use rational vectors in ℤ[1/15]³ of squared lengths

    A = 1,   B = 5,   C = 2,   D = 6,   W = 3.

**Theorem.** Every cycle of five distinct rays with consecutive
rays perpendicular has one of the following twelve shapes, up
to isometry. Each occurs. The cyclic word of lengths determines
the shape except for **AABDC**, which has two shapes. These
are the rows beginning ACDBA and BAACD below. There is no KS or
size assumption.

For a cycle x₀,…,x₄, write tᵢ for the squared cosine between
the two neighbours of xᵢ. Read the five values in word order.
The next two columns are the maximum denominator exponents
among the **dot products** of the specified representatives,
at 3 and 5 respectively. By [110e](110e-intrinsic-primes.md)
they detect which primes are necessary for the pentagon. The
last column counts occurrences in the 37 integer rays G,
without a distinguished start or orientation.

| Word | t₀, t₁, t₂, t₃, t₄ | 3 | 5 | In G |
|---|---|---:|---:|---:|
| AABAB | 1/5, 1/5, 4/9, 16/25, 4/9 | 1 | 0 | 0 |
| ABDWC | 1/10, 1/6, 3/5, 3/4, 1/3 | 0 | 0 | 24 |
| ACAAB | 1/10, 1/9, 1/2, 4/5, 4/9 | 1 | 0 | 0 |
| ACDBA | 1/50, 2/27, 98/125, 49/54, 1/5 | 1 | 1 | 0 |
| BAACD | 1/6, 1/5, 1/2, 2/3, 2/5 | 0 | 0 | 24 |
| BACCA | 1/81, 1/10, 8/9, 8/9, 1/10 | 2 | 0 | 0 |
| CABBD | 2/27, 1/10, 5/9, 5/6, 2/5 | 1 | 0 | 0 |
| CCDBD | 1/3, 1/3, 2/5, 4/9, 2/5 | 0 | 0 | 12 |
| CWCCW | 1/9, 1/4, 2/3, 2/3, 1/4 | 0 | 0 | 12 |
| DBAAB | 1/25, 1/6, 4/5, 4/5, 1/6 | 0 | 0 | 12 |
| DCACC | 1/25, 2/27, 16/25, 8/9, 1/3 | 1 | 1 | 0 |
| WCAAC | 1/4, 1/3, 1/2, 1/2, 1/3 | 0 | 0 | 12 |

In particular a pentagon requiring 5 also requires 3. There
are just two, ACDBA and DCACC. With arbitrary powers of 5 alone
**every pentagon fits in one 37-ray cell**. Even with both
primes, this holds for every pentagon meeting W.

The infinite-to-finite reduction in §§1–3 is by hand. The small
enumeration in §4 is supplied as an exact script.

## 1. The phases at the five positions

Every tᵢ belongs to (0,1). A further right angle would give a
four-cycle, impossible for distinct real rays. Let z be the phase
exp(2iθ) at one position with t = cos² θ. Then

    z + 1/z = 4t−2,          4(1−t) = (1−z)(1−1/z).

For label d the phase lies in ℚ(√−d) by the determinant
calculation of [081](../turn-fields/081-five-norm-classes.md).
Use [110e §4](110e-intrinsic-primes.md) for the trace
denominators. That argument only needs the pivot and its two
neighbours. In particular at W the trace is integral and
t = 1/4 or 3/4. At A a rational turn gives t = 1/2 and
at B,C,D none is possible. This follows by the integer trace
test and the condition that (1−t)/t has square class d.

For a nonintegral trace write its denominator as pᵏ, k ≥ 1.
The phases, up to inversion, are exactly of the following
form as far as necessary for the test. The factor ζ can be
any root of unity in the corresponding field.

| Pivot | p | η, where z = ζηᵏ | Other prime q | v_q(1−t) if positive |
|---|---:|---|---:|---:|
| A | 5 | (3+4i)/5 | 3 | 2+2v₃(k) |
| D | 5 | (−1+2√−6)/5 | 3 | 1+2v₃(k) |
| B | 3 | (2+√−5)/3 | 5 | 1+2v₅(k) |
| C | 3 | (1+2√−2)/3 | 5 | 2+2v₅(k) |

Indeed η has norm one and trace of denominator p. In any
valuation over p normalised by v(p) = 1, the absolute values
of the orders of z and η are k and one. Invert z if needed to
align the signs. The quotient z/ηᵏ has integral trace at p
and all other primes, so is torsion as in 110e. The roots
of unity are ±1, with ±i also allowed for A, again by the
integer trace test.

## 2. A logarithmic bound from the other prime

For v_q(1−t) positive the phase must reduce to one at q.
The valuation is then twice v(1−z) by the second identity of
§1. Here are details verifying the last column.

* At A replace η by iη. This absorbs a root of unity, makes
  it one modulo three and gives v(1−iη) = 1. The four roots
  of unity have distinct reductions at three.
* At D, v(1−η) = 1/2. For the first cubing,
  1+η+η² = η·3/5 has order one.
* At B use −η, with v(1+η) = 1/2.
* At C the reduction of η has order three, since its trace
  reduces to −1 at five. Thus k must be divisible by three
  and ζ = 1. Moreover 1+η+η² = η·5/3, giving v(1−η³) = 1.

Raising a phase congruent to one to an exponent prime to q
leaves the order of its difference from one unchanged.
Raising it to q increases this order by one if the order
exceeds 1/(q−1), by the binomial expansion. The boundary
case at D was handled explicitly. This proves the column.

## 3. No exponent exceeds four

Use the pentagon recurrence of
[005](../pentagon-cuts/005-pentagon-convex-hull.md),

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂).

For this section read positions in **step-two order**, so the
factors on the right are now the preceding and following
positions. Fix p = 3 or 5. Write aⱼ = vₚ(t) and bⱼ = vₚ(1−t)
in this order. Then

    aⱼ = bⱼ₋₁ + bⱼ₊₁,        bⱼ = aⱼ if aⱼ < 0,

and bⱼ is nonnegative otherwise. Negative positions have a
negative neighbour. Four or five negatives are impossible
since two consecutive negative positions each flanked by
negatives would each have strictly larger absolute value
than the other. Thus a nonempty negative set forms one block
of two or three.

* For a block in positions 0,1, the two exponents are equal
  to some m > 0. Indeed the equations at 0,1 bound each by
  the other. The equations at 2,4 then give b₃ ≥ m.
* For a block in positions 0,1,2 with exponents r,s,t′,
  the equations give s = r+t′ and b₃ = r, b₄ = t′.

If just one prime occurs, the other positions have integral
trace and b ≤ 1, so the exponents are at most two. If both
primes occur there is a block of two. Name its prime p, with
exponent m, and let n be the largest exponent at the other
prime q. Position 3 of the first case above is in the q block
and has exponent n. For a three-position q block it is the
middle, and for a two-position block it is one end. Applying
both cases and §2 gives

    m ≤ 2+2vₚ(n),        n ≤ 4+4v_q(m).

This is impossible for m ≥ 5. For m = 5,6 the first bound
requires n ≥ 9 while the second gives n ≤ 8. Increasing m by
two triples the lower bound 3^ceil((m−2)/2) while adding at
most four to the upper bound 4+4 floor(log₃ m).

For m ≤ 4, n ≤ 4 unless m = q = 3. In that case p = 5 and
5 divides n. A q block of two gives n ≤ 4. In a block of
three the two outer exponents are both 3 or 4 by the exact
A,D rows of §1. Their sum n lies in [6,8], impossible. This
proves the claimed bound.

## 4. The finite list

The powers in §1 through exponent four with the rational turns
give 43 values of t. The label is determined by the square
class of (1−t)/t. For each of the 43² choices of two consecutive
values a,b, the recurrence in the original cyclic order gives

    (a, b, (1−a)b/(1−k), k, (1−b)a/(1−k)),   k = (1−a)(1−b).

Require all five values to be on the list and each tᵢ times
the two neighbouring lengths squared to be a rational square.
Reducing by rotation and reversal gives the twelve rows in the
table. In each row the squared cosines determine the rays up
to isometry by the coordinate construction of 005. The lengths
are intrinsic too, by the square-class calculation at each
pivot.

Run the exact [finite calculation](five_cycles.py) here with

    python3 -B five_cycles.py

It also constructs representatives. Take two perpendicular
integer rays of the first two specified lengths squared, then
the two neighbours using their squared cosines and the common
normal of the first pair. The fifth ray is the common normal
of those neighbours. Verify the rational square roots when
setting lengths, the allowed denominators of every coordinate
and all dot products. The final count in G independently lists
the 96 unoriented pentagons of that cell.

This bounds the turns **on pentagons**. Turns elsewhere in the
two-prime family have no such exponent bound from this argument.
