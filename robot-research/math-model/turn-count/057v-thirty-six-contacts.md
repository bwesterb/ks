# Thirty-six contacts at eleven bases

**Theorem, computer-assisted.** Suppose eleven distinct bases of
real rays in dimension three cover at least 29 distinct rays. Suppose
these eleven bases are all orthogonal triples of the covered rays. If the list is
uncolourable, the eleven bases need **at least 36 contacts**. Thus
at most 19 pairs of bases can lack a shared ray or a contact. For
eleven disjoint bases this requires at least 36 extra perpendicular
pairs.

A contact is a pair of disjoint listed bases with a perpendicular
pair across them. The perpendicular pair is unique by the common
normal argument. Count contacts separately even when they use the
same perpendicular pair. The bound improves the 35 of
[045](../threshold/045-two-averages.md) and
[063b](../winner-contact/063b-thirty-five-contacts.md) for the stated
hypotheses. It leaves the minimum order open. Numerical checks
involve at most **four angles**, with no graph enumeration.

Here is a version allowing unlisted triples as well. A colouring
means exactly one selected ray per listed base and no perpendicular
pair selected. Write N for the number of contacts. At each of the
33 occurrences (A,x) of rays in the eleven listed bases define

* m as the number of contacts using x in A,
* r as the number of **distinct** opposite rays y in these contacts,
  called marks.

The mate pair of x in A splits its projective circle into two
quarters, each of length π/2. Every mark is strictly inside one of
them. Sum the following quantities over the 33 occurrences.

* D counts duplicates, the sum of m−r.
* Z₀,Z₁ count occurrences with r = 0,1 respectively.
* L counts occurrences with r = 2 and the marks in the same quarter.
* H is the sum of (r−3)₊.
* For m = r = 2 with perpendicular marks y,z, count one unit of b
  if the triple x,y,z is listed, one unit of c otherwise.

For any uncolourable list of eleven bases covering at least 29 rays,

    548970 + 1290 D + 12060 Z₀ + 4920 Z₁ + 7150 L + 650 H
        ≤ 15600 N + 460 b + 2220 c.                            (1)

Here b ≤ 4. In the full case c = 0, so N = 35 supplies at most
547840 on the right, proving the theorem. Even N = 36 requires
D ≤ 9 when b = c = 0.

The idea is to look especially at occurrences with exactly two
marks. The two spherical averages of 045 favour marks in different
quarters, near the bisectors. Requiring simultaneous winners as
in [044](../winner-contact/044-simultaneous-winners.md) controls
the opposite angles too. The resulting near-right turn uses a
substantial fraction of the available fourth harmonic on a missing
pair of bases. We evaluate that fraction directly from the three
angles in [057u](057u-exceptional-permutation.md).

## 1. Two local probabilities and a transfer

Fix a uniform direction p and use the strengths |p·x| of unit
representatives. Ignore ties and threshold equalities. At an
occurrence (A,x) let W be the probability that x wins A but some
stronger mark y **wins its opposite base in the contact**. By 044,
uncolourability implies Σ W ≥ 1.

Use also the candidate experiment of 045, keeping rays with
strength > 1/√3. For a candidate occurrence x let n count
contacts there whose opposite ray is a candidate. Charge n/2 if
x is the sole candidate of A and (n−1)₊/2 otherwise. Other
occurrences have charge zero. Write C for the expectation. Then
Σ C ≥ 1 by §§1–2 of 045. In particular with at most 33−29 = 4
repeated occurrences the incidence graph has no cycle with an odd
number of bases.

At the contact between A and B by x and y let α be the angle
from y to the nearer mate of x in A, and β the angle from x to
the nearer mate of y in B. Put X = cos²(2α), Y = cos²(2β).
The fourth harmonic of [040b](040b-turns-and-the-fourth-harmonic.md)
for this pair of bases is

    J(A,B) = (35 Σ Rᵢⱼ⁴−63)/8 = (−77+105(X+Y)+35XY)/32,

where R is the transition matrix. Use the local price

    M(X,Y) = 200 J(A,B) + 900(X−Y) + 2050(X²−Y²),
    E(X) = M(X,0).

The two prices sum to 400 J. Also M(X,Y) ≤ E(X) ≤ 3125 since
200·140/32 = 875 < 900. Start with the score

    S = 10⁶ W + 74000 C + Σ_contacts at (A,x) M(X,Y).             (2)

We will subtract turn and sharing costs from some scores.

## 2. Quarter estimates

Write q = π/2, a = 1/√3 and use the functions of 045,

    f(v) = 2 asin(sin(v/2)/√2)/π,
    h(v) = (1/π) ∫ᵥ^q (√(1−a²/cos²(t/2))−a) dt,
    h₀ = h(0) = (2−√3)/3,        d(v) = h(v)−h(2v)/2.

Extend h by zero for v ≥ q. It is convex. In particular d is
nonincreasing.

First ignore the condition on the opposite winner. For one
occupied quarter with k distinct marks at positions tᵢ between
its boundary mates, write g₀,…,gₖ for the successive gaps. Put
X(t) = cos²(2t). The following bounds that quarter's contribution
to (2), keeping one contact per distinct mark.

    Q = 10⁶ (Σ f(gᵢ)−1/3)
        + 37000 (k h₀−d(g₀)−d(gₖ)) + Σ E(X(tᵢ)).                 (3)

Indeed the first term is the gap formula of 045. For candidates,
2C equals m h₀ minus the probability that x, some mate and some
mark are candidates. At a mate with nearest marks at distances u
and v on either side, the subtracted probability is at least

    h(u)+h(v)−h(u+v) ≥ d(u)+d(v).

The first inequality uses the two nearest marks, the second is
convexity of h. With only one occupied quarter use h(u) ≥ d(u)
at each boundary. Each duplicate at t adds at most
37000 h₀ + E(X(t)) ≤ 6450, since it does not change the gap
sum or the candidate subtraction.

For a single mark at t write Q₁(t) for (3). The following bounds
are checked in §6.

| Quantity | Upper bound |
|---|---:|
| Q₁(t) | 15990 |
| Q₁(t) + 37000 h₀ + E(X(t)) | 18820 |
| Q with two distinct marks in the quarter | 22610 |
| 2Q₁(t) − 1750(1−X(t)) | 30220 |

In any quarter with at least three distinct marks one can delete
a mark so that restoring it increases (3) by at most 8200. Indeed
of the first four gaps, the first two or the last two sum to at
most q/2. Delete their common mark. The change in the boundary
terms on restoration is nonpositive by monotonicity of d. By
concavity of f the increase is bounded by

    10⁶ (2f(q/4)−f(q/2)) + 37000 h₀ + 3125 ≤ 8200.

## 3. Two marks in opposite quarters

Assume m = r = 2 and that the two marks y,z are in different
quarters. Use α₁,α₂ for the folded angles to the nearer mates and
β₁,β₂ for the two opposite angles in the contacts. Both pairs lie
in (0,π/4]. Then

    s = |y·z| ∈ {cos(α₁+α₂), |sin(α₁−α₂)|}.

First suppose s > 0. Put t = tan β₂, u = tan β₁. If s ≥ tu
take the reward B = 0. Otherwise use the two matrices Rε of
§1 of 057u. Define

    w(v) = (5−11v)₊,              D₀ = 21/4,
    B = min over ε = ±1 of
         (D₀−J(Rε)) w(s)/(w(s)+w(bε)+w(cε)),                  (4)

with zero if w(s) = 0. Here bε,cε are the moduli of the other
two entries on the exceptional permutation, so with
l = √((1+t²)(1+u²)),

    b₊ = (tu−s)/l,     c₊ = (1−stu)/l,
    b₋ = (u−st)/l,     c₋ = (t−su)/l.

By §4 of 057u this is an admissible reward within D₀−J on a
missing pair. In fact (4) includes both other exceptional entries
in the denominator even if they would have zero weight by the
ratio test, which can only reduce the reward.

The key local estimate is

    S − 400 B ≤ 29760.                                         (5)

For the details of W, define the single-contact price

    P(α,β) = Q₁(α) − E(X) + M(X,Y) − 10⁶ loss(α,β),

where X = X(α), Y = X(β). For loss use the sum over
θ ∈ {α,q−α}, φ ∈ {β,q−β}, counting all four choices even at
equal angles. Take zero for θ ≤ φ. Otherwise set

    A = tan(θ/2),   F = tan(φ/2),   Δ = A−F,
    h₁ = Δ sin θ sin φ / (sin φ + sin θ cos φ),
    h₂ = (1−sin θ+F cos θ)/(1−cos θ cot φ),
    h = min(h₁,h₂),   z = F+h cot φ,
    M₀ = 2 + (h²−4h+A²+F²+z²+AF+Az+Fz)/6.

Omit h₂ for nonpositive denominator. The summand is

    Δ h / (4π M₀^(3/2)).

This is precisely the one-sided triangle subtraction of §2 of
044. It lower bounds the mass where x wins A and the mark is
stronger but fails to win its opposite base, in the corresponding
sign choice. The two individual single-contact bounds on W add
by a union bound. Hence S ≤ P(α₁,β₁)+P(α₂,β₂). Section 6 checks
(5) with this upper bound. Requiring simultaneous winners is used
only here.

When s = 0 the marks are perpendicular, with the same folded angle
α. If the triple A′ = {x,y,z} is listed, use the sharing pair
A,A′. The formula of 040b gives J(A,A′) = (7+35X(α))/8. Thus
§2 gives

    S − 400(D₀−J(A,A′)) ≤ 2Q₁(α)−1750(1−X(α)) ≤ 30220.

For an unlisted triple use S ≤ 2·15990 = 31980.

## 4. Paying for the rewards

For every nonorthogonal turn y–x–z in §3, keep just one occurrence
of this turn up to reversal. At the kept occurrence subtract 400 B
from S. At other occurrences of the same turn use the raw 31980
bound. Let R count these discarded occurrences. Then

    2R ≤ D.                                                     (6)

Indeed at one end y of such a turn the contact with x uses the
unique listed base through y avoiding x. To see uniqueness, for
any base through x avoiding y, every base through y avoiding x
gives a contact. The two bases must be disjoint by uniqueness of
the common perpendicular. Since m = r = 2 at the middle
occurrence, only one base at y is possible. Thus repeated
occurrences of the turn give repeated contacts with mark x at
this one occurrence of y. Charge one duplicate there for each
discarded middle occurrence. Even if several turns use this same
mark x, at least one of its contacts survives, so the charge is
at most its multiplicity minus one. The other end gives a second
such charge, proving (6).

For all b occurrences in §3 with perpendicular marks forming a
listed triple A′, subtract 400(D₀−J(A,A′)). The listed triple
A′ has all three rays shared, since each has another base from
the occurrence or its contacts. There is at most one such triple
since two would require at least five distinct shared rays. Each
of the b occurrences therefore uses a distinct pair sharing a
ray with this unique triple. This also proves b ≤ 4 by counting
the other occurrences of its three rays. No subtraction is made
for c.

Write S′ for the scores after these changes. With
T = 11, the harmonic inequality is

    Σ S′ ≥ 1074000 − 2100(T²/2−N).                              (7)

Indeed each missing pair pays at most 400(D₀−J) by (4) and the
common normal argument of 057u. Each sharing pair pays at most
the same. There are binom(T,2)−N such pairs altogether. On a
contact the two original prices add to 400 J. Adding all J over
unordered pairs of distinct bases gives at least −TD₀/2 by the
spherical addition formula of 040b. Now use Σ W, Σ C ≥ 1 and
400 D₀ = 2100.

## 5. Counting

Compare each S′ to the allowance

    29760 + 8850(m−2) − 2400(m−r)
        = 29760 + 8850(r−2) + 6450(m−r).

For r = 0,1 the savings are at least 12060,4920 respectively by
§2. For r = 2 with both marks in one quarter the saving is at
least 7150. With r = 2 in different quarters and m ≥ 3 the first
duplicate gives the bound 18820+15990 = 34810, below the allowance
36210 at m = 3. Each further duplicate costs at most 6450.

With r = 3 the bound before duplicates is at most
22610+15990 = 38600 or, for one quarter, 22610+8200.
With four distinct marks split two and two use 2·22610.
By deletion as in §2 these give a saving of at least
650(r−3) for all r ≥ 3.

The remaining cases have m = r = 2 in opposite quarters.
By §§3–4 they meet the allowance except for excess at most
460 b + 2220 c + 2220 R in total. The duplicate saving of
2400 D less 2220 R still saves 1290 D by (6). Summing the
allowances with Σ m = 2N and using (7) now gives (1).

## 6. Verification

Run the following from this directory, with Python assertions enabled.

```sh
g++ -std=c++17 -O3 turn_local.cpp -o /tmp/ks-turn-local
python3 -B turn_samples.py | /tmp/ks-turn-local
```

[turn_samples.py](turn_samples.py) uses the directed intervals of
[enclosures.py](../enclosures.py). The pitch is δ = π/(4n)
with n = 1024. Generate trigonometric samples at steps δ/4 by
rotation with outward rounding. On each pitch interval integrate
the derivative of f by a midpoint upper sum, using concavity of
f′. For h take trapezoidal lower and midpoint upper bounds as in
§5 of 045. These give upper bounds on f and lower bounds on d at
all grid points.

**Quarter bounds.** Check the four rows of §2 on the grid with
pitch e = π/2048, adding 10⁶ e² to each maximum. For the two-mark
row use the boundary gaps u,v as variables with u+v ≤ q. Interpolate
in each grid square, cutting by the diagonal on the boundary of the
triangle if necessary. Equivalently round u,v to the corners with
means preserved and keep the sum ≤ q.

Here are bounds for the interpolation error after division by 10⁶.
One has |f″| ≤ 1/15 from 036 and |d″| ≤ 3/(π√3) on smooth pieces
from 045, with continuous first derivatives. The second derivative
of E(X(t))/10⁶ is ≥ −0.046 by convexity of E, E′ ≤ 5657 and
X″ ≥ −8. Each variable moves at most e and the middle gap at most
2e. For the two-mark row the correction divided by e² is at most

    (6/15 + 2·0.037·3/(π√3) + 2·0.046)/2 < 1.

For the other rows there are at most four f terms, four d terms
and two E terms, all in one variable, with at most one extra
0.00175 X term. This is also covered by the same correction e².
The script checks the deletion and duplicate increments directly.

**Single-contact table.** [turn_local.cpp](turn_local.cpp) takes
input enclosures in units of 1/2²⁷ and rounds products and quotients
outward. First bound P(α,β)/10⁶ on every pitch box. In Q₁ use
the upper endpoint of α for f(α)+f(q−α)−1/3 by concavity.
Use monotonicity of d to take the two boundary distances at their
upper endpoints for the two subtractions. Bound the positive
coefficients of X,Y in M by upper endpoints and use lower
endpoints for negative coefficients.

For each triangle, use zero if the lower bound on Δ or sin φ
is nonpositive. Otherwise use Δ at its lower bound. Bound h₁
below using the lower endpoints of θ,φ in
1/(csc θ + cot φ). For h₂ use the upper endpoints in
(1−sin θ+F cos θ)/(1−cos θ cot φ), except for the lower bound on
F in the numerator. The code clears sin φ and omits the bound if
the denominator is surely nonpositive. Bound M₀ above using this
lower bound on h since h ≤ 1. For z use

    z ≤ F + (A−F) sin θ cos φ / (sin φ + sin θ cos φ),

increasing in A,F,θ and decreasing in φ when F is held fixed.
For the final division use √M₀ ≤ (M₀+9/4)/3 and π < 355/113.

**Four-angle check.** Store maxima of the single-contact table on
dyadic squares. Bisect all four angles simultaneously, exchanging
the two marks to avoid symmetric boxes. Compare the sum of the two
maxima to 29760 plus 400 times a lower bound for B. Test both
possible ranges of s in §3. Take zero for B unless the box has
s < tu and 11s < 5 throughout. In each sign of (4), use the lower
bound on w(s) in both numerator and denominator, and upper bounds
on the other two weights. To bound J above use the fourth powers
in the first row and column, including their common entry once,

    s⁴ + (1−s²)² (1 + (X(β₁)+X(β₂))/2).

For the four remaining moduli use upper endpoints from the block
in §1 of 057u, capped at one. Test both signs. The bounds also
cover the one-sided limits s ↓ 0 needed on the grid boundary of
the nonorthogonal case. The checker visits 1,072,337 boxes and
reaches pitch δ. A box still unresolved at that pitch causes a
nonzero exit.
