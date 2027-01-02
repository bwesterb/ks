# Two pentagons suffice for the two-prime family

Consider a ray-critical uncolourable family of real rays in
dimension three with rational squared cosines, using all
geometric bases and perpendicularities. Suppose its turns
have rational rank four modulo π. Use the labels of
[081d](../turn-fields/081d-equality-at-four-angles.md)
for squared lengths of rational representatives after rotation,

    A = 1,    B = a,    C = 2,    D = 6,    W = 3,

where a is squarefree and 5 modulo 24. A pentagon means
five distinct rays with cyclically consecutive perpendicularities.

**Theorem, by hand.** Suppose there is one pentagon W C A B D
and one pentagon avoiding W. They need not meet. Then **a = 5**
and the representatives can all be taken in **ℤ[1/15]³** in
the same frame. The parameter X of the first pentagon is 1/3.

This removes the nonmixed W pentagon hypothesis of
[110g](110g-three-kinds-of-pentagon.md). In particular all
pentagons in the system belong to the [twelve shapes](110f-twelve-pentagons.md).
We do not know that the two witnesses always exist.

## 1. Denominators in the two pentagons

As in 110g, the first pentagon gives

    X = U/V,  U = u²,  V = 3b²,  V−U = 2w²,  N = (3V+U)/2,

where u,b,w are positive odd integers, U,V are coprime,
gcd(N,3V) = 1, 3V/2 < N < 2V and [N] = a in square classes.
Write h = v₃(V), which is odd. If V is a power of three,
[110g §§2–4](110g-three-kinds-of-pentagon.md) already give the
result. Henceforth take **p₀ ≠ 3 dividing V**. Then −2 is a
square modulo p₀ by U+2w² = V. This excludes 5 and 7. Thus

    p₀ ≥ 11,       V ≥ 363,       N ≥ 545.                      (1)

At each pivot let t be the squared cosine between its two
cycle neighbours and z the phase of twice the angle. We use

    T(z) = z+1/z = 4t−2,       4(1−t) = (1−z)(1−1/z).

For any such phase of squared pivot length d we have
z ∈ ℚ(√−d), [t] equal to the product of the neighbouring
labels and [1−t] = d[t]. The same phase formulas apply when
complementing the angle, replacing z by −z and t by 1−t.

Choose reference phases from the mixed pentagon by
[081f](../turn-fields/081f-three-pentagon-shapes.md).
At D take the complementary angle.

| Pivot | Phase | t | Denominator of T |
|---|---|---|---|
| A | α | U/(2N) | N |
| D | δ | 2U/N | N |
| B | β | (1−X)/4 | V |
| C | γ | X | V |

At each label the turn rank is one. Hence the trace
denominators are powers Nⁿ at A,D and V^λ at B,C with
**rational** exponents. Indeed two phases at a label have
equal nonzero powers up to inversion if neither is torsion,
and the trace denominator of a power is the corresponding
power of that denominator. More precisely, for exponent k/f
in lowest terms and reference phase ρ, after inversion if
needed,

    zᶠ = ζρᵏ,                                                     (2)

where ζ is a root of unity in the same quadratic field.
It is ±1, also ±i at A. Exponent zero on the second pentagon
is possible only at A with t = 1/2 by the integral trace test.
All these statements include complements of the turns.

## 2. Two integrality tests

Use valuations extending vₚ, normalised by vₚ(p) = 1.
At an odd prime where 1−t has positive order the phase is a
unit reducing to one. The order of 1−z is half that of 1−t.

* At A, if 1−t has positive order at **every p dividing V**,
  the exponent n is a positive integer and

      vₚ(1−t) = vₚ(3V) + 2vₚ(n)       for every p dividing V.    (3)

* At B, if 1−t has positive order at **every q dividing N**,
  the exponent λ is a positive integer and

      v_q(1−t) = v_q(N) + 2v_q(λ)      for every q dividing N.    (4)

Indeed the reference values of 1−t are 3V/(2N) and N/(2V)
respectively. Both sides of (2) without ζ reduce to one,
so ζ = 1. The exponent is positive. Write it as k/f as in
(2). The reference denominator H, equal to N or V, is an
f-th power Lᶠ of an integer by unique factorisation in ℤ.
In both cases f is odd since H is nonsquare.

Take integers e,j with ef+jk = 1. Then η = ρᵉzʲ has
ηᶠ = ρ, ηᵏ = z, trace denominator L, and reduces to one
at all the specified primes. At each such prime,

    v(1−ηᶠ) = v(1−η) + v(f).

Indeed v(1−η) ≥ 1/2 as the field is quadratic. At three in
the A case it is at least one since −1 is nonsquare there.
Thus v(1−η) > 1/(p−1) in all cases and binomial expansion
suffices. The rational number 2−T(η) is positive, at most
four and of denominator L. Its orders at the specified
primes give

    4L ≥ 3V/f²  at A,        4L ≥ N/f²  at B.

In either case L^(f−1) < 8f²/3. At A, L ≥ 5 excludes f ≥ 3
already at 5² > 24 and then by growth. At B, L ≥ 3 excludes
f ≥ 5. For f = 3 at B there is no loss from f at any prime
of N, so 4L ≥ N > 3L³/2, impossible. This proves integrality.
The same binomial calculation for ρᵏ gives (3) and (4).

We need just two observations at D. If n is integral and
v₃(1−t) > 0 then z = δⁿ up to inversion, by reduction at
three in (2). In that event

    v₃(1−t) = 1 + 2v₃(n)                                         (5)

by [110g §3](110g-three-kinds-of-pentagon.md), whose cubing
calculation uses only 3 dividing V. And for n = 1,2 the
squared cosines reduce at p₀ to 4,49 respectively, since
2U/N ≡ 4 and doubling gives (2t−1)². **Neither is one**.

## 3. Two B,C positions on the pentagon avoiding W

Write tᵢ for the turns on this second pentagon, numbering
in the original cyclic order. By
[110f §3](110f-twelve-pentagons.md), applied to

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂),                                       (6)

the denominators at each odd prime occupy a block of two
or three in **step-two** order, if present. All primes of
V occupy the same block, and similarly for N, by §1. Both
blocks occur since two rational turns would force W by
[081e](../turn-fields/081e-rational-pentagons.md).

First let positions 2,4 form the V block. Their trace
denominators are both V^λ. Positions 0,1,3 are A or D.
Positions 0 and 1 are consecutive so both are A, since AD
and DD are impossible by
[081c](../turn-fields/081c-equality-at-five-classes.md).
Use exponents n₀,n₁,n at 0,1,3 respectively. The N block
lies in the order 1,3,0 and contains position 3. Hence

    n = n₀+n₁ > 0,       vₚ(1−t₃) ≥ λ vₚ(V)    for p dividing V,
    v_q(1−t₂) ≥ n₁ v_q(N),    v_q(1−t₄) ≥ n₀ v_q(N)    for q dividing N.

These follow from (6) or the block rules of 110f, dividing
orders by the corresponding orders of V,N. When n₀,n₁ are
both positive, the last two inequalities are equalities.

### Position 3 is A

By (3), n is a positive integer. The neighbours at 2 and
at 4 have rational unit representatives integral at two.
Thus t₂,t₄ each have denominator V^λ. Comparing the numerators
of their complements with the bounds above gives

    N^(n/2) ≤ V^λ ≤ 3V n² < 2N n².

This excludes n ≥ 3 by √N > 18 at n = 3 and then growth.
For n = 1,2 apply (3) at p₀ to get λ ≤ 1. But λh is even
since t₂ is a rational square. Thus λ < 1.

Now t₀,t₁ are integral at every prime of V and their
complements are units there by t₃ = (1−t₀)(1−t₁). Using

    t₂(1−t₃) = (1−t₀)t₁,         t₄(1−t₃) = (1−t₁)t₀

and (3), both t₀ and t₁ have positive order at all these
primes. Apply the A test to **both complementary turns**.
Then n₀,n₁ are positive integers, so N ≤ V^λ, a contradiction.

### Position 3 is D

Positions 2 and 4 cannot both be C. Indeed the consecutive
A's at 0,1 have distinct indices of their odd coordinate,
while AC and CD preserve the index as in 081c. Take position
2 to be B. Since [t₁] = a, we have n₁ > 0. Thus the B test
applies at 2, and λ is integral. It is odd since [t₂] = 6
and h is odd.

**If position 4 is also B**, the two phases at 2,4 agree
up to inversion and sign by (2). The values cannot be
complementary since t₂+t₄ < 1 by (6). Hence t₂ = t₄,
t₀ = t₁, n₀ = n₁ = n/2. With y = 1−t₀,

    t₂ = y/(1+y).

The denominator of y is Q = N^(n/2), using integrality at
two of the representatives at its two odd-norm neighbours.
Thus V^λ ≤ 2Q. Also Q ≤ N λ² by (4), so V^(λ−1) ≤ 4λ².
By (1) this forces λ = 1. Then (4) and the equalities for
the N block give n/2 = 1. This contradicts the observation
at D after (5), since t₃ reduces to one at p₀.

**If position 4 is C**, write Pⱼ for the trace polynomial,
Pⱼ(z+1/z) = zʲ+z⁻ʲ. For odd λ, powering a phase to λ
preserves the square class of its squared cosine, since
cos(λθ)/cos θ is a polynomial in cos² θ. Here t₂ and t₄
both have class 6. For β the reference class is 6, for γ it
is 3, and complementation multiplies by the pivot label.
Equation (2) therefore gives

    t₂ = (2+P_λ(−1−X))/4,        t₄ = (2−P_λ(4X−2))/4.

If a prime divides U, it is odd and prime to 3VN. Reducing
there gives 1−t₄ = 0 since P_λ(−2) = −2, whereas t₂ is
1 or 1/4 since P_λ(−1) is 2 or −1. This contradicts
t₂ = (1−t₀)(1−t₄), as t₀ is integral there. Thus U = 1.

Now 2N = (3b)²+1. By Størmer's theorem on odd powers,
as stated in [Abu Muriefah and Arif, Lemma 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC4FD00687E9F81FB0C35E5C8E404C92/S0004972700031580a.pdf/on_a_diophantine_equation.pdf#page=2),
N cannot be an odd power of exponent greater than one.
Since N is nonsquare it is no proper power. Thus n₀,n₁
are integers.

At p₀ and at three the A reference phase reduces to one.
The phases at 0,1 therefore reduce to fourth roots of unity
by (2), and t₀,t₁ each reduce to 0, 1/2 or 1, with the
same choice at both primes. At p₀ we have
(1−t₀)(1−t₁) ≡ 1. This requires t₀,t₁ ≡ 0 by p₀ ≥ 11.
So 1−t₀ must also reduce to one at three. But by the two
trace formulas and monicity,

    1−t₀ = t₂/(1−t₄) ≡ (−1/4)^λ ≡ −1    modulo three,

since X has negative order there. This is impossible.

## 4. Three B,C positions on the pentagon avoiding W

The remaining possibility puts the N block at 2,4 with
common exponent n > 0. Positions 0,1,3 have V exponents
s,r,r+s respectively, with r,s positive. The block rules give

    vₚ(1−t₂) = r vₚ(V),    vₚ(1−t₄) = s vₚ(V)    for p dividing V,
    v_q(1−t₃) ≥ n v_q(N)    for q dividing N.

**Suppose position 2 or 4 is A**, say 2. By (3), n is a
positive integer and

    r = 1 + (1+2v₃(n))/h > 1.

Apply (3) at p₀ to see that p₀ divides n. At position 4
use (3) or (5), according to its label. With e = v₃(n)
we obtain r+s ≤ 4+4e. Bounding the numerator of 1−t₃ gives

    Nⁿ ≤ 4V^(r+s),       n ≥ 11·3ᵉ.

This is impossible by (1), since 11·3ᵉ > 5+4e.

**Both positions 2,4 are D.** Equal exponents at the same
label give phases agreeing up to inversion and a root of
unity, by taking a common power. At D the root is ±1, and
t₂+t₄ < 1 excludes complements. Thus t₂ = t₄ and t₀ = t₁.

Positions 0 and 1 are both C. Indeed BC is impossible and
two adjacent B's would have different indices, whereas
the path via 2,3,4 preserves index. Position 3 must be B,
since a pentagon entirely in C,D contradicts the alternating
sign rule of [081c](../turn-fields/081c-equality-at-five-classes.md)
for perpendicular even-norm rays.

Put λ = r+s = 2r. By (4) at position 3 this is an integer,
and it is even since λh = 2rh is even. We have Nⁿ ≤ N λ².
With y = 1−t₀, again t₂ = y/(1+y). The denominator of
y = t₂/(1−t₂) is at most 4Nⁿ. Hence

    V^(λ/2) ≤ 4Nⁿ < 8V λ².

This excludes λ ≥ 4, already at V > 8·4². For λ = 2,
(4) gives n ≤ 1 and r = 1. Now [t₀] = 3 and [y] = 6.
Thus the order of t₀ at two is even while that of y is
odd. Since t₀+y = 1, the former order is zero
and y has positive order. The denominator of y is therefore
exactly V and its numerator even. Thus t₂ has odd denominator
strictly larger than V, giving

    Nⁿ > V > N/2.

But N^(1−n) is an integer. This forces n = 1, contrary to
the reduction at p₀ for D after (5). This rules out the
last case and proves the theorem.
