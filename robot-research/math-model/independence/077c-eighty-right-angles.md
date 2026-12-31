# Eighty right angles put ten of thirty rays in one cap

**Theorem.** Let X consist of thirty distinct real rays in three
dimensions. If there are at least **80 perpendicular pairs**, then
some pole p satisfies |p·x| > 1/√2 for at least ten rays, with
unit representatives. In particular these ten are mutually
nonorthogonal. No covering hypothesis is needed.

This is a hand proof. The cap count controls one global matrix.
The absence of four-cycles then forces the corresponding matrices
on all thirty perpendicular circles to be nearly scalar. The
last step compares these errors on the rays of larger degree.

Combined with [077b](077b-seventy-four-right-angles.md), among
thirty rays covered by bases only **75 through 79** perpendicular
pairs remain open for the independent-ten question. An independent
ten need not hit all bases.

## 1. Second moments, globally and on the circles

Use the Frobenius inner product and norm. Put

    Pₓ = xxᵀ,     Qₓ = Pₓ − I/3,     S = Σ Pₓ = 10I + D,
    δ = ‖D‖².

Suppose every open 45° cap selects at most nine. With uniform
p let Y be the number selected and put c = 1/√2. Then

    E(9−Y) = 9 − 30(1−c) = 15√2 − 21,
    E[(Y−9) Qₚ] = (c/4) D.

Indeed the mean of Qₚ vanishes, and its integral over the
projective cap of x is Qₓ times the integral of (3t²−1)/2
from c to 1, by averaging around x. Since 9−Y is nonnegative
and ‖Qₚ‖² = 2/3,

    δ ≤ (64/3)(15√2−21)² < 97/100.                             (1)

Write m for the number of perpendicular pairs, x ~ y for
perpendicularity, and dₓ for the degree. At each x put

    Sₓ = Σ_{y ~ x} Pᵧ,     Vₓ = Sₓ − (dₓ/2)(I−Pₓ).

The second matrix is traceless and supported on the plane normal
to x. The following identity works in any order n with S = Σ Pₓ.

    Σ ‖Vₓ‖² + Σ_{y,z remote} (y·z)²
       = 2m + tr(S²) − n − (1/2) Σ dₓ².                       (2)

The remote sum uses **ordered distinct pairs with no common
perpendicular in X**. Indeed ‖Vₓ‖² = tr(Sₓ²) − dₓ²/2.
Summing the diagonal terms in tr(Sₓ²) gives 2m. Every other
ordered pair is counted exactly once or is remote, by uniqueness
of the common perpendicular.

Now tr(S²) = 300 + δ. Since d² ≥ 11d−30 on integers, the right
side of (2) is at most 720−9m+δ. Thus m ≤ 80. At 80, any degree
outside {5,6} would lower the bound by at least 1, impossible.
Let B be the twenty rays of degree five and C the ten of degree
six. We have

    Σ ‖Vₓ‖² ≤ δ.                                               (3)

## 2. A sign forced by the larger degrees

Set F = Σ_{x in C} Qₓ. Summing the definition of V gives

    Σ Vₓ = (3/2) Σ dₓ Qₓ = (3/2)(5D+F).

We claim

    ⟨D,F⟩ ≤ −(47/20) δ.                                       (4)

Let πₓ denote orthogonal projection onto the traceless symmetric
matrices supported on x⊥. By writing D in blocks around x,

    ‖πₓ D‖² = δ − 2 xᵀD²x + (xᵀDx)²/2
             ≤ δ − (3/2) xᵀD²x.

Summing gives at most 15δ − (3/2)tr(D³) ≤ (125/8)δ.
Indeed |tr(D³)| ≤ δ^(3/2)/√6 for three eigenvalues summing to
zero. Squaring, this follows from the discriminant identity

    Π_{i<j}(λᵢ−λⱼ)² = δ³/2 − 3 tr(D³)² ≥ 0.

Use δ < 1. Since ⟨D,Vₓ⟩ = ⟨πₓ D,Vₓ⟩, Cauchy and (3) give

    ⟨D,F⟩ ≤ ((2/3)√(125/8) − 5) δ,

which implies (4).

## 3. What the same sign costs locally

Write e for the number of edges within C and kᵧ for the number
of neighbours of y in C. For each x in C,

    10 + ⟨D,Qₓ⟩ = xᵀ S x
      ≥ 1 + Σ_{y ~ x} (xᵀ Sᵧ x − 1)
      = 10 + kₓ/2 + Σ_{y ~ x} ⟨Vᵧ,Pₓ⟩.

The inequality uses uniqueness of a common perpendicular again.
Subtracting 1 in the parentheses removes x itself. The final
constant is 1+6(5/2−1).

At y put Hᵧ = Σ_{x ~ y, x in C} Pₓ. Sum over C and apply (4).

    e + (47/20)δ ≤ −Σ ⟨Vᵧ,Hᵧ⟩.                               (5)

For each y we can bound the summand above by ‖Vᵧ‖ bᵧ, taking
either of the following bounds for bᵧ.

* Use ‖πᵧ Hᵧ‖ ≤ kᵧ/√2 since each neighbour contributes a
  matrix of norm 1/√2 after projection.
* Use (dᵧ−kᵧ)/√2. Indeed the complementary sum Sᵧ−Hᵧ gives
  ⟨Vᵧ,Sᵧ−Hᵧ⟩ = ‖Vᵧ‖² − ⟨Vᵧ,Hᵧ⟩. The same norm argument
  applies on this side.

Put L = Σ bᵧ², always using the better bound. By (3) and (5),

    e + (47/20)δ ≤ √(Lδ).                                      (6)

## 4. Counting the ten large vertices

Let q of the e edges have no common neighbour. Counting pairs
within C via common neighbours gives

    Σ kᵧ = 60,     Σ kᵧ² ≤ 150−2q.

On C the k sum is 2e, so the sum of squares is at least 2e.
On B use k² ≥ 5k−6 to get at least 180−10e. Consequently e ≥ 4.
Each bᵧ² on B is at most 2. On C use kᵧ²/2, obtaining

    L ≤ 40 + (150 − (180−10e))/2 = 25+5e.

For e ≥ 5 this contradicts (6). In fact even at δ = 1 we have
e + 47/20 > √(25+5e), and the ratio of the left side of (6)
to √δ increases as δ decreases from 1. Zero is immediate.

Finally take e = 4. There are only two units of slack.

    Σ_{y in B} (kᵧ−2)(kᵧ−3) + Σ_{y in C} kᵧ(kᵧ−1) + 2q ≤ 2.

There is no triangle within C, since it would contribute at
least six to the second sum. Hence every one of the 4−q edges
with a common neighbour has it in B. At most 1−q vertices in
B can have k ≥ 4. Each such vertex can witness at most two of
the edges, since perpendicular pairs among its neighbours form
a matching. All other B vertices witness at most one. Thus at
least (4−q)−(1−q) = **three distinct B vertices** witness edges.

At any such y we may use bᵧ² ≤ 1/2. For k = 2 or 3 the two
perpendicular neighbours contribute I−Pᵧ to Hᵧ and disappear
under πᵧ, leaving at most one term. For k ≥ 4 use the
complement. Also Σ_{y in C} kᵧ² ≤ 150−140 = 10. Thus

    L ≤ 40 − 3(2−1/2) + 10/2 = 40.5.

This contradicts (6) even at δ = 97/100, since

    (4 + (47/20)(97/100))² > 40.5 · 97/100.

This finishes the proof.
