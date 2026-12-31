# Thirty-seven contacts for eleven disjoint bases

**Theorem, computer-assisted.** Suppose a family of eleven pairwise
disjoint bases of real rays in dimension three has no further
orthogonal triple on the covered rays. If it is uncolourable then
the eleven bases have **at least 37 contacts**. At 37 every ray
needs **at least two extra neighbours**. For any ray with exactly
two, the neighbours lie in opposite quarters of its projective
circle between the mates.

Together with [057w](057w-thirty-seven-with-sharing.md), this gives
37 contacts at **every order** for eleven geometric bases. Here a
contact is an unordered pair of disjoint bases with a perpendicular
pair across them. In the disjoint case contacts are in bijection
with extra perpendicular pairs, those belonging to no base.
A colouring selects one ray per base and no perpendicular pair.
No minimality assumption or graph enumeration is needed.

This strengthens [057v](057v-thirty-six-contacts.md) for the disjoint
case by evaluating **two turns at the same occurrence** when
three marks are present. We use only the ordinary uniform pole
ranking. One new ingredient is to subtract a region where just
one mark is stronger than the winner but fails to win its own
base. Another is a transfer between contact ends that varies as a
quartic polynomial in the imbalance. All numerical verification is
on local angular profiles with at most six angles.

## 1. Averaging at a contact and a missing pair

We first allow T distinct listed bases, with arbitrary sharing.
At the occurrence of x in A, call a ray y a mark if x,y supply a
contact between A and another listed base B. Use m for the number
of contacts at the occurrence and r for the number of distinct
marks. The two counts may differ when a mark occurs in multiple
opposite bases.

Take the absolute projections on a uniform pole as strengths.
Ignore ties of measure zero. Let W be the probability that x wins
A but some stronger mark y wins its opposite base B. By
[044](../winner-contact/044-simultaneous-winners.md), Σ W ≥ 1
in an uncolourable family.

For the contact at x,y let α be the angle from y to the nearer
mate of x in A. Let β be the opposite angle, from x to the nearer
mate of y in B. Write X(t) = cos²(2t), X = X(α), Y = X(β).
Take the fourth harmonic of [040b](040b-turns-and-the-fourth-harmonic.md)
for each pair of bases, where R is its transition matrix,

    J(R) = (35 Σ Rᵢⱼ⁴−63)/8,        D₀ = J(I) = 21/4.

For contact pairs J = (−77+105(X+Y)+35XY)/32. Use the prices

    μ = 385,
    d(X) = 1450X + 2090X² − 6240X³ + 5690X⁴,
    M(X,Y) = μ J/2 + d(X) − d(Y),        E(X) = M(X,0).

The two ends sum to μ J. Moreover M increases in X and decreases
in Y. Indeed

    d′(X) = 1450 + X(4180−18720X+22760X²) ≥ 1450 > μ·140/64.

In particular M(X,Y) ≤ E(X) ≤ 3159.

Start the score at each occurrence at

    S = 10⁶ W + Σ_contacts at the occurrence M(X,Y).

At a **private** ray x, occurring just once, we may use the reward
B of [057v §3](057v-thirty-six-contacts.md) on any turn y–x–z
with distinct nonorthogonal marks. For clarity write s = |y·z|
and let t,u be the tangents of the opposite angles at z,y. Use
zero if s ≥ tu. Otherwise the two possible transition matrices
R₊,R₋ between the supplying bases are in
[057u §1](057u-exceptional-permutation.md). Put

    w(s) = (5−11s)₊,        l = √((1+t²)(1+u²)),
    (b₊,c₊) = (tu−s,1−stu)/l,   (b₋,c₋) = (u−st,t−su)/l,
    B = min over ε = ±1 of
         (D₀−J(Rε)) w(s)/(w(s)+w(bε)+w(cε)),

using zero when w(s) = 0. Deduct μ B for each turn used, counting
each once up to reversal. By 057u the total paid by a missing
pair, meaning disjoint without contact, is at most μ(D₀−J).
Several turns may use the same end incidence.

Write S′ for the adjusted score. We may also deduct μ(D₀−J)
once per sharing pair from the total. If N counts contacts, then

    10⁶ ≤ Σ S′ + μ D₀ (T²/2−N).                                 (1)

Indeed the ordered sum of J is nonnegative, so the unordered
distinct-pair sum is at least −TD₀/2. There are binom(T,2)−N
sharing or missing pairs. These facts and the contact prices prove
(1) as in §4 of 057v.

## 2. A private ray

**Local claim.** Suppose x is private and no two of its marks are
perpendicular. With a suitable choice of turns,

    S′ ≤ 27850 + 5100(m−2) − 1000(m−r).                         (2)

For m = 0 the score is zero. For m = 1 it is at most 15100.
For m = r = 2 with both marks in one quarter it is at most 18780.
In particular the hypotheses on x hold at every private ray when
the list contains all geometric triples on the covered rays.

Here are all cases other than m = r = 2,3 in two quarters.
Ignore the win condition at the opposite ends. In a quarter of
length q = π/2 with k distinct marks at positions aᵢ and successive
gaps g₀,…,gₖ, bound the score before duplicates or turn deductions by

    Q = 10⁶(Σ f(gᵢ)−1/3) + Σ E(X(aᵢ)),
    f(v) = 2 asin(sin(v/2)/√2)/π.

This is the usual gap calculation of
[045 §3](../threshold/045-two-averages.md). Each duplicate adds
at most E at the same position since the first term is unchanged.
The following bounds are verified in §5.

| Quarter | Upper bound |
|---|---:|
| One mark | 15100 |
| One mark used twice | 14700 |
| Two distinct marks | 18780 |
| Three distinct marks | 22300 |

* With four distinct marks in the two quarters the sum is at most
  max(15100+22300,2·18780) = 37560, below 38050. In any quarter
  with at least three marks one may delete a mark whose restoration
  costs at most 5000. Indeed among the first four gaps two
  consecutive ones sum to at most q/2. Delete their common mark.
  Concavity bounds the increment by
  10⁶(2f(q/4)−f(q/2)) + E(1) ≤ 5000.
  This covers four marks in one quarter and then every r ≥ 5.
* Duplicates each cost at most 3159, below the 4100 allowed.
  For r = 2 in opposite quarters with a duplicate use
  14700+15100 = 29800 for the first three contacts, below 31950.
  For r = 3 with a duplicate use 18780+15100+3159 = 37039
  for the first four contacts, below 37050.

This proves (2) apart from the two cases considered next.

## 3. Subtracting a failed comparison with a unique stronger mark

Take m = r and one or two marks in the quarter under consideration.
In the gap bound subtract the probability that x wins, just one
mark y is stronger in that quarter, and y loses its opposite base.
Such subtractions for the two marks of a common quarter are
disjoint. The remaining bounds for different quarters may be
summed by the union bound.

Use the projective chart from §2 of 044. In units of the strength
of y, the absolute coordinates in the x,y,x×y frame are
(1−v,1,w). Here v ≥ 0 is the deficit of x and w ≥ 0. For the
four sign choices take θ to be the angular distance from y to
the boundary mate on the side of the projected pole, and φ one
of β,q−β. Both choices of θ are paired with both choices of φ.
The area element per choice is

    dv dw / (2π(1+(1−v)²+w²)^(3/2)).

For a lone mark set γ = θ and H = 1. If there are two marks in
the quarter let δ be their angular separation.

* On the side towards the other mark, set γ = δ and H = 1.
* On the side away from the other mark, set γ = θ and H = 1−cos δ.

Write A = tan(γ/2), F = tan(φ/2). Use the region

    0 ≤ v ≤ min((A−w)sin γ, 1−sin θ+w cos θ, (w−F)tan φ, H).    (3)

This ensures the required subtraction. For a lone mark these
are the inequalities of 044. Towards the other mark we have
δ ≤ θ and w ≤ tan(δ/2). The bound 1−v ≥ cos δ+w sin δ
controls the other mark, and also the first mate since cos t +
w sin t decreases for δ ≤ t ≤ θ. Away from the other mark,
θ+δ ≤ q gives w ≤ tan(θ/2) ≤ cos δ/(1+sin δ). Thus the other
mark has relative strength |cos δ−w sin δ| ≤ cos δ, covered by
the height cap H.

For A > F put Δ = A−F and take

    h₁ = Δ sin γ sin φ / (sin φ + sin γ cos φ),
    h₂ = (1−sin θ+F cos θ)/(1−cos θ cot φ),
    h = min(h₁,h₂,H),        z = F+h cot φ.

Omit h₂ for nonpositive denominator. The triangle with vertices
(w,v) = (F,0),(A,0),(z,h) lies in (3) by checking the vertices.
As in 044 it contributes at least

    Δ h / (4π M₀^(3/2)),
    M₀ = 2 + (h²−4h+A²+F²+z²+AF+Az+Fz)/6.

Use zero for A ≤ F. Denote the sum over the four sign choices by
loss at the mark in question.

## 4. The two angular checks

For one mark in a quarter, folded position a and opposite angle c,
write

    P(a,c) = 10⁶(f(a)+f(q−a)−1/3−loss) + M(X(a),X(c)).

At m = r = 2 in opposite quarters use the one available turn. As
in 057v the two possible dot product moduli for folded positions
a,b are cos(a+b) and |sin(a−b)|. We check

    P(a,c)+P(b,d)−μ B ≤ 27850

for both moduli and opposite angles c,d.

At m = r = 3 put the two marks in one quarter at u,q−v in
increasing order. Put the singleton in the opposite quarter at
q+t, with t ≤ q/2 by reflection. Its opposite angle is c. Use
the two turns joining the singleton to the other two marks, with
moduli

    sin|u−t|,           sin|v−(q−t)|.

Let Q₂(u,v) be the quarter bound Q at u,q−v. For each of these
two marks, with own position a and opposite angle b, define

    cost = E(X(a)) − M(X(a),X(b)) + μ B + 10⁶ loss.

We check

    Q₂(u,v) + P(t,c) − cost₁ − cost₂ ≤ 32950.

For fixed u,v,t,c the two costs depend on separate opposite
angles. Thus we can minimise each independently. This completes
(2) subject to the checks in §5.

**Summation.** In the disjoint case all occurrences are private
and Σ m = 2N. By (1) and (2),

    10⁶ ≤ 52950 T + 1010.625 T² + 8178.75 N.

At T = 11 the right side equals 999170.625 for N = 36 and
1007349.375 for N = 37. In the latter case the margin of
7349.375 cannot pay even one occurrence with m = 0 or 1. Those
save at least 17650 or 22750−15100 = 7650. Two marks in a
common quarter at m = 2 would save 27850−18780 = 9070. This
proves the theorem.

## 5. Reproduction and error bounds

Run the following in this directory, leaving assertions enabled.

```sh
g++ -std=c++17 -O3 three_marks.cpp -o /tmp/ks-three-marks
python3 -B three_samples.py | /tmp/ks-three-marks
```

[three_samples.py](three_samples.py) uses the directed samples of
057v at pitch p = π/(4n), n = 1024. It maximises the quarter
expression for one through three marks on the ordered grid of
pitch e = 2p. At each new mark keep the maximum at each possible
last position, adding f of the new gap and E of the new mark.
Finish with the last gap. For one mark used twice double only
the E term.

Add 2·10⁶ e² for interpolation. Round each ordered position to
adjacent grid points preserving its mean and the ordering, using
a common uniform random number for all roundings. Each gap moves
by at most 2e. After division by 10⁶ the second derivative of
E(X(t)) is at least −0.244, since E′ ≤ 30000, E″ ≥ −1000,
|X′| ≤ 2 and |X″| ≤ 8. Using |f″| ≤ 1/15 the error in units
of 10⁶ e² is at most (4·4/15+3·0.244)/2 < 2 for up to three
marks. The rounded upper bounds are 15094,18774,22228 and
14631 for a single repeated mark.

[three_marks.cpp](three_marks.cpp) uses units of 1/2²⁷ and
directed integer arithmetic. The table for P and the check at
two marks follow §6 of 057v. Use the monotonicity of M in each
argument to enclose it, and the same two-sign block formula to
bound B below. For Q₂ make a second table of maxima on dyadic
squares. Bound each pitch box by its maximum valid corner and 90
extra units. In fact rounding u,v preserving means and u+v ≤ q
costs at most

    10⁶ p² (6/15 + 2·0.244)/2 < 10⁶ p²,

and p² is less than 90 units.

At three marks bisect u,v,t,c simultaneously. For each mark of
the double quarter bisect its opposite angle separately down to
the current box width. Bound each cost below by the sum of the
following lower bounds.

* For E−M use the largest X and smallest Y, since this difference
  is d(Y)−μ(105+35X)Y/64. It decreases with X and increases
  with Y.
* For B use the range of the corresponding modulus and the
  current two opposite-angle intervals.
* For each triangle of §3 use the lower bound on Δ and the
  lower endpoints of γ,φ in h₁/Δ. Bound h₂ below with upper
  endpoints of θ,φ and the lower bound on F. Use the lower
  bound on H as well. The rest of the evaluation follows
  §6 of 057v with γ replacing θ for A and the upper bound
  on z. The second mate inequality still uses θ.

Keep the minimum of the bounds on the opposite-angle pieces.
A piece whose lower bound already reaches that minimum needs
no further subdivision. If the four-variable box is unresolved
at pitch p the checker fails. The three-mark check visits
261867 boxes and 15186080 opposite-angle intervals, reaching
width 4p. The two-mark check visits 6012641 boxes, reaching p.
