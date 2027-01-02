# At turn rank four all mixed pentagons are congruent

Work in a ray-critical real KS system whose squared cosines are
rational. Impose all geometric perpendicularities and bases. Suppose
the rank of the turns over ℚ modulo π is **four**, the minimum in
[081b](081b-four-independent-angles.md). Use
[081d](081d-equality-at-four-angles.md) to rotate to primitive
integer representatives. Name the squarefree parts of their squared
lengths as follows.

| Name | A | B | C | D | W |
|---|---:|---:|---:|---:|---:|
| Label | 1 | a | 2 | 6 | 3 |

Here a ≡ 5 modulo 24. At each of the first four labels the turns have
rank one, and at W they are rational multiples of π.

**Theorem, by hand.** Up to isometry there are at most **three**
shapes of pentagons touching W in the entire system. In the order of
the labels the squared cosines between neighbours are as follows.

| Labels around the pentagon | Squared cosines at the five positions |
|---|---|
| W C A A C | 1/4, 1/3, 1/2, 1/2, 1/3 |
| C W C C W | 1/9, 1/4, 2/3, 2/3, 1/4 |
| W C A B D | 3/4, X, X/(3+X), (1−X)/4, 3(1−X)/(3+X) |

Call the third type mixed. **The same X works for every mixed
pentagon**, even on disjoint rays. All three rows occur in
Conway–Kochen 31 with [counts](rational_pentagons.py) 12, 12 and 16
and X = 1/3.

There is also a test on **all** rings in a system containing even
one mixed pentagon. Each ring contains two nonconsecutive pivots
from A,D,W. It also contains two nonconsecutive pivots from B,C,W
or A with a 45° turn, allowing a mixture of these possibilities.
Here a ring uses the completed frames as in
[080](080-integral-turns-in-every-ring.md). The A,B,C,D,W labels
are on the actual rays where it changes frame.

## 1. Which pentagons are possible?

Orient a W ray temporarily with squared length three and choose
rational representatives of squared lengths 1,a,2,6 on the other
labels. The denominators of these coordinates are odd. Indeed the
squared length of a primitive integer vector has order at two
at most one. A or B has a single odd coordinate and C or D a
single even coordinate. Call its position the index.

At W all neighbours are C or D. Neighbours in distinct frames have
squared cosine 1/4 for equal labels and 3/4 for different labels.
This follows from rational turns and the square class of the
squared cosine, which is the product of the labels. Hence their
dot product is ±1 or ±3, so their indices are different by
the parity rule of [081c](081c-equality-at-five-classes.md).

If W occurs twice on a pentagon, use
[081e](081e-rational-pentagons.md) for the second row. Suppose
it occurs once. Its two pentagon neighbours have different
indices by the previous paragraph. Off W a perpendicular pair
involving C or D preserves index. Thus the opposite edge must
join two rays in A or B, the only way to change index on the
other three steps. A neighbour of C on this edge must be A,
and one of D must be B by 081c.

Two C's give the first row by the unit-edge theorem of 081e.
Two D's are impossible. In fact the two B's on the opposite
edge have rational common normal e of squared length one.
If the D's are d and d′, write

    d = u e + v b,                d′ = u′ e + v′ b′,

where b,b′ are the two perpendicular B's in suitable order.
Then uu′ = ±3 and 6 = u² + av² = u′² + av′². If u has positive
order at three, 6−u² has order one while av² has even order.
Thus neither u nor u′ has positive order, a contradiction.

With one C and one D the turn at W has squared cosine 3/4.
Put X equal to the squared cosine at C. The last row now
follows by substitution in the recurrence of
[005](../pentagon-cuts/005-pentagon-convex-hull.md). As there,
the row determines the pentagon up to isometry.

## 2. Two denominators

The square classes of X and 1−X are 3 and 6, using the two
neighbours A,W and the pivot C. In particular both have odd
order at three, so both orders are negative. Write X = U/V
in lowest terms. Then

    U = u²,       V = 3t²,        V−U = 2w²,        N = (3V+U)/2

with positive integers u,t,w. The dot product of the A,W
representatives is odd at two, so X ≡ 3 modulo eight. Thus
U,V and N are odd. The integers N and V are coprime and

    3V/2 < N < 2V.                                                 (1)

For an angle θ put z = exp(2iθ) and write d(z) for the
denominator of z+1/z = 4 cos² θ−2 in lowest terms. Use the
actual angle between the two neighbours. Complementing it
does not change d. At the four positions C,B,A,D the
denominators are respectively

    V, V, N, N.

Indeed the traces are 4X−2, −1−X, 2U/N−2 and 12w²/N−2,
and N is prime to 3w by the defining equations.

The elementary fact used repeatedly below is

    d(zᵏ) = d(z)^|k|         for k a nonzero integer.              (2)

The new trace is a monic integer polynomial of degree |k| in
the old one, by multiplying by the trace and subtracting the
preceding term. At rank one, any two nonrational turns at
a fixed label give powers of their phases agreeing up to
inversion, on clearing denominators and killing torsion.
Thus their trace denominators have equal positive powers.

For the ring statement take a prime dividing V and extend
the valuation to the coordinates. By (2) **all** turns at C,B
are nonintegral there, while every turn at A,D,W is integral.
Indeed for odd primes nonintegrality of the trace equals
nonintegrality of the squared cosine. A rational turn has
integral trace. Use [080](080-integral-turns-in-every-ring.md).
At a prime dividing N the nonintegral turns are precisely
those at D and the nonrational ones at A. This gives the other
claim.

## 3. Comparing two copies

First suppose two mixed pentagons have equal V. At C the two
phases have some equal positive powers up to inversion by
(2). Their quotient, after a possible inversion, is a root
of unity in ℚ(√−2) by [081b §4](081b-four-independent-angles.md).
It is ±1, since the trace of a root of unity here must be one
of 0, ±1, ±2 and the field contains neither i nor √−3.
Consequently the squared cosines agree or are complementary.
The latter have different square classes, so X agrees.

Suppose now that V₁ < V₂. The C turns and (2) give

    V₁ = vᵐ,       V₂ = vⁿ,       m < n,       v ≥ 3,

by prime factorisation. Both exponents are odd since the orders
at three are odd. Apply the same argument to the A turns,

    N₁ = Lʳ,       N₂ = Lˢ,        1 ≤ r < s,        gcd(r,s) = 1,

where N₂ > N₁ by (1). We will show that r = 1, but s must
then be too large for (1).

At A the phases zⱼ belong to ℚ(i). The formula for the
squared cosine gives

    tan θⱼ = 3tⱼ/uⱼ,           zⱼ = (uⱼ+3itⱼ)/(uⱼ−3itⱼ).        (3)

Take the acute angles. In particular zⱼ ≡ 1 modulo three.
The quotient of z₁ˢ and z₂ʳ, inverting the second if needed,
is a root of unity by (2) and the rank assumption. The only
root of unity in ℚ(i) congruent to one modulo three is one.
So, after possible conjugation of z₂, we can write

    z₁ = zʳ,             z₂ = zˢ,             d(z) = L.

Indeed use z = z₁ᵃ z₂ᵇ where ar+bs = 1.

Since t₁ divides t₂, both phases are one modulo 3t₁ by (3),
with denominators prime to 3t₁. So is z. The rational number

    2 − z − 1/z = |z−1|²

is positive, at most four, with denominator L and numerator
a multiple of 9t₁² = 3V₁. Therefore L ≥ 3V₁/4. Since N₁ ≥ 5
and N₁ < 2V₁, this implies r = 1. Indeed r ≥ 2 would give
9V₁²/16 < 2V₁, hence V₁ = 3, in which case N₁ = 5 is not a
proper power.

Now z₂ = z₁ˢ. The order at three of zⱼ−1 is
(1+ord₃ Vⱼ)/2 by (3). For Gaussian rationals take the
minimum order of the real and imaginary parts. For z ≡ 1
modulo three, cubing adds one to the order of z−1 and
raising to a power prime to three leaves it unchanged,
by binomial expansion. Hence

    ord₃ s = (n−m) ord₃(v)/2 ≥ (n−m)/2,
    s ≥ 3^((n−m)/2) ≥ n−m+1.

In particular s ≥ 3 and ms ≥ n. But then

    N₂ = N₁ˢ > (3/2)ˢ v^(ms) > 2 V₂,

contradicting (1). This proves the common shape assertion.
