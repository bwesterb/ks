# Three kinds of pentagon force the two-prime family

Work with a ray-critical real KS system of rational squared
cosines and minimum turn rank four. By
[081d](../turn-fields/081d-equality-at-four-angles.md) rotate to
rational representatives of squared lengths

    A = 1,   B = a,   C = 2,   D = 6,   W = 3,

where a is squarefree and 5 modulo 24. Use words for successive
rays on a pentagon, allowing reversal and cyclic shifts.

**Theorem, by hand.** Suppose three kinds of pentagon occur.

* One is mixed, W C A B D.
* One meets W and is not mixed.
* One avoids W.

Then **a = 5**, and in a common orthonormal frame all those
representatives lie in **ℤ[1/15]³**. The mixed pentagon
parameter X of [081f](../turn-fields/081f-three-pentagon-shapes.md)
is 1/3. The pentagons need not meet one another.

In particular the [twelve shapes](110f-twelve-pentagons.md)
and [two component tests](110e-intrinsic-primes.md) apply.
Any counterexample through 31 other than Conway–Kochen under
these assumptions requires **both** primes. No primitive norm
bound or prior restriction on the denominator primes is needed.

The second hypothesis can be weakened to the presence of
any turn at C for which the trace 4 cos² θ−2 has denominator
a power of three alone. We do not prove the three occurrences
necessary.

## 1. Parameters from the first two witnesses

At a pivot of length squared d let t be the squared cosine
between cycle neighbours, z = exp(2iθ) the doubled phase and
T = 4t−2 = z+1/z its trace. Then z lies in ℚ(√−d). At each
label any two nontorsion phases agree after taking nonzero
integer powers, by turn rank four. The trace denominator
of a power zᵇ is the |b|-th power of the original denominator
by the monic trace polynomials of 081f. Its prime divisors
are therefore the same for all irrational turns at that label.

Use the mixed pentagon of 081f and write, in lowest terms,

    X = U/V,  U = u²,  V = 3b²,  V−U = 2w²,  N = (3V+U)/2.

Here u,b,w are positive
and odd, N is prime to 3V and

    3V/2 < N < 2V,       [N] = a.

The last identity in square classes follows because at A the
squared cosine is U/(2N) and has class 2a. Exponents of
denominators below always refer to the **trace**, which is
what removes possible powers of two.

At the B,C turns the mixed pentagon has trace denominator V.
At A,D it has denominator N. The nonmixed W pentagon is one
of the other two rows in 081f, both giving a C turn with
trace denominator a nontrivial power of three. Thus

    V = 3ʰ,            h odd.

So every B,C turn has trace denominator a positive power of
three. Such turns cannot be rational multiples of π by [081b](../turn-fields/081b-four-independent-angles.md).
If h = 1 then U = 1, and [110e §5](110e-intrinsic-primes.md)
gives the conclusion. Suppose h ≥ 3. In particular N > 40.

## 2. A proper power is impossible

We claim N is not a proper power. Otherwise write N = Lᵏ.
The square class a is nontrivial, so k ≥ 3 is odd and L ≥ 5.
Consider the Gaussian rational

    α = (u+3bi)/(u−3bi).

Its squared cosine (2+α+1/α)/4 is U/(2N). Also
g = (u+3bi)/(1+i) is a Gaussian integer of norm N coprime
to its conjugate. No prime over two occurs by oddness of N.
Any other common factor would divide u and 3b, impossible.

The Euclidean algorithm in ℤ[i] follows by rounding both
coordinates of a quotient to the nearest integers, giving a
remainder of at most half the divisor's norm. By unique
factorisation g is a unit times a k-th power since g times
its conjugate is Lᵏ. Thus α = ηᵏ with η a Gaussian rational
of norm one, absorbing the unit since k is odd. The trace
denominator of η is L, by the power formula.

Reduce at three in ℤ[i], whose residue field has nine elements.
Since α reduces to one and k is odd, η reduces to one as
well. Its order is zero because its norm is one. Writing v
for order at three,

    (h+1)/2 = v(1−α) = v(1−η)+v₃(k).

This follows directly by factoring out powers prime to three
and expanding cubes. Hence 2−η−1/η has order h+1−2v₃(k).
It is positive and at most four, with denominator L, so

    4L ≥ 3V/k²,      L^(k−1) < 8k²/3.

The second inequality is impossible already at k = 3, since 5² > 24,
and the left grows by at least five per step.

Consequently any nonintegral trace at A or D has denominator
**Nⁿ for an integer n ≥ 1**. Indeed taking equal phase powers
makes the two trace denominators have equal positive powers,
and the prime exponents of N have greatest common divisor one.

## 3. What a turn congruent to zero angle costs

At A use α as above. At D use the phase δ of the complement
of the mixed angle, with squared cosine 2U/N. This is the
complement since the original is 3w²/N. Both phases reduce
to one at three, by 4(1−t) = (1−z)(1−1/z).

For any turn at the same label with denominator Nⁿ its phase
is, up to inversion, αⁿ or δⁿ times a root of unity. This
follows by comparing powers and denominators. If v₃(1−t) > 0
the root of unity is one, since ±1 at D and ±1,±i at A have
distinct reductions. In particular

    v₃(1−t) = h+1+2v₃(n)      at A,
               1+2v₃(n)      at D.                            (1)

For D the initial order of 1−δ is 1/2. For the first cubing

    1+δ+δ² = δ(8U/N−1) = δ·3(5U−V)/(2N)

has order one. Subsequent cubings add one to the order of the
difference from one as at A. This proves (1).

We record also a small impossibility used twice below.

    V+w² cannot be an integer square.                          (2)

Otherwise (c−w)(c+w) = V with positive c. Since w is prime
to three, these two powers of three would have to be 1,V.
But 2w < 2√V < V−1 for V ≥ 27.

## 4. A pentagon avoiding W

Write tᵢ for the five squared cosines at the positions of
this pentagon. Use the block calculation of
[110f §3](110f-twelve-pentagons.md), a direct consequence of

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂).                                  (3)

For each of 3 and the primes of N, the positions with
a denominator at that prime form an empty set or a block
of two or three in step-two order. All primes of N give
the same block by §2. Both blocks occur since otherwise
there would be at least two rational turns, which would
force W by [081e](../turn-fields/081e-rational-pentagons.md).

For clarity, in a block of two the exponents are equal
and the middle of the remaining three positions has
v(1−t) at least this exponent. In a block of three the
middle exponent is the sum of the two outer ones. Each
of the other two positions has v(1−t) equal to one of the
outer exponents. For the primes of N divide orders by
v(N) when using this description.

### Two positions at three

Number the rays in their original cycle so positions 2,4 are
the block at three. They are B or C, and positions 0,1,3
are A or D. Positions 0 and 1 are consecutive so both
must be A, since AD and DD are impossible by
[081c](../turn-fields/081c-equality-at-five-classes.md).

Let m be the common trace exponent at three. The N block
lies in step-two order 1,3,0 and includes position 3. Write
n for its exponent there. The larger exponent at 0,1 is
at least ⌈n/2⌉, using exponent zero for a rational turn.
Thus for some j = 2 or 4 the numerator of 1−tⱼ in lowest
terms is divisible by N^⌈n/2⌉. For a three-position block
use the two outer exponents, and for a two-position block
use the middle of the complement. Also v₃(1−t₃) ≥ m.

If position 3 is D, then the denominator of tⱼ divides
2·3ᵐ. Indeed its two neighbours have lengths squared 1,6,
and our representatives are integral at two by 110e §1.
Consequently by (1)

    N^⌈n/2⌉ ≤ 2·3ᵐ ≤ 6n²,

impossible at n = 1,2 and thereafter by steps of two.
If position 3 is A, the two neighbours have rational unit
representatives. Hence

    N^⌈n/2⌉ ≤ 3ᵐ ≤ 3V n² < 2N n².

For n ≥ 3 this is impossible at 3,4 and thereafter by
steps of two. For n = 1,2, (1) gives m ≤ h+1. Now N
must divide 3ᵐ(1−tⱼ) and V < N < 3V < 2N. We get
m = h+1 and

    tⱼ = (3V−N)/(3V) = (V+w²)/(3V).

This contradicts (2), since tⱼ is a rational square and
3V is an integer square.

### Three positions at three

Instead let positions 2,4 form the N block, with exponent n
at both. Both are A or D. At 0,1,3 we have B or C. If r
and s are the orders at three of 1−t₂ and 1−t₄, these are
positive and the trace exponents at 0,1,3 are r,s,r+s
respectively by (3). The numerator of 1−t₃ is divisible
by Nⁿ.

If 2,4 have the same label, then t₂ = t₄ by §3. Hence
t₀ = t₁ and with y = 1−t₀ we have t₂ = y/(1+y).
The denominator of y is at most 4·3ʳ and y < 1, so

    Nⁿ ≤ 8·3ʳ ≤ 24V·3^(2v₃(n)) < 16N·3^(2v₃(n)).

This excludes n = 2 directly and n ≥ 3 by N > 40 and
N^(n−1) > 16n². If 2,4 have different labels, then t₃
is between A and D rays and its denominator divides
2·3^(r+s). By (1)

    Nⁿ ≤ 2·3^(r+s) = 18V·3^(4v₃(n)) < 12N·3^(4v₃(n)).

This again excludes n = 2 directly and n ≥ 3 by
N^(n−1) > 12n⁴. So n = 1.

At a D position we now have 2U/N, and at A we have U/(2N).
If one is D, take it at position 4. Then

    1−t₀ = t₂/(1−t₄) = U/(6w²) or 2U/(3w²).

This number has denominator dividing 4·3ʳ. As w is odd
and prime to 3U, w = 1. But U = V−2 ≥ 25 would give
1−t₀ > 1.

So both are A and

    1−t₀ = U/(3V),      t₀ = (3V−U)/(3V).

The square class of t₀ is the label at 1. It cannot be B
since a divides N and 3V−U is prime to N. It cannot be C
since then (3V−U)/2 = V+w² is a square, again contradicting
(2). This exhausts the two block sizes and proves the theorem.
