# Six bases can avoid a whole closed 30° cap

**Theorem, computer-assisted.** For any six real orthogonal
bases in dimension three and any unit vector Y there is a
direction q such that the rule

    select v exactly when |v·q| > 1/√2

meets all six bases without selecting any of their rays
in the closed 30° cap about Y. Use unit representatives
and projective angles, so the cap is given by |v·Y|² ≥ 3/4.

Thus **any number of marked rays in this cap can all
receive zero** on up to six listed bases, respecting every
perpendicular pair. Marks outside the listed bases may
simply be given zero. Bases can share rays, and additional
unlisted bases are allowed. The selection rule is independent
by Bessel's inequality.

Compare the sharper radius 35.26…° when every basis
meets the marks, in [065b](../cap-types/065b-angular-cost.md).
Here the bases missing the marks are arbitrary. The proof
uses only one-dimensional angular estimates. When at least
three bases meet the cap, q can be chosen at one of
**32 fixed latitudes** relative to Y, with a successful
fraction of azimuths at least 0.000351.

This also gives the complement of the kind of conclusion
in [027e](../zero-arcs/027e-propagating-margins.md).
There every selected ray is bounded away from a plane.
Here every selected ray is bounded away from a line.

## 1. Random azimuth at a given latitude

We may pad a shorter list to six bases. A basis contains at
most one mark in the cap. With at most two such bases, take
a common normal X of the at most two marks occurring in
the bases. By [025b](../cap-cover/025b-seven-cannot-cover.md)
there is a direction q with |q·X| > 1/√2 meeting every basis
by the stated rule. Thus neither mark is selected.

Suppose at least three bases have a mark. Use coordinates
with Y vertical. Choose a vertical component t for q from

    1/128, 2/128, …, 32/128,

then sample its azimuth uniformly. Every such q automatically
avoids selecting a marked ray, since its absolute dot product
with one is at most

    (√3+√15)/8 < 1/√2.

Indeed the angular separation is at least acos(1/4)−30°.

For a ray of squared height c = |Y·v|², put ρ = 1/√2.
If c = 1 the chance of selection is zero. Otherwise the
probability of selection at latitude t is

    π⁻¹ Σ_{±} acos(min(1, (ρ ± t√c)/√((1−t²)(1−c)))).             (1)

Orient v towards Y. At azimuth difference φ its dot product
with q is t√c + √((1−t²)(1−c)) cos φ. The two tails outside
[−ρ,ρ] give (1).

Within a basis selections are disjoint events.

* A basis with a mark needs a choice in the two remaining
  slots. Their squared heights sum to at most 1/4.
* A full basis, meaning one with no mark, has three slots
  whose squared heights sum to one.

If the expected number of bases hit exceeds five, some q
works. The probability of hitting all six is at least the
excess, since at most five are hit on failure.

## 2. Why several distributions help

For a fixed probability distribution on the 32 values of t,
use (1) to compute lower bounds a and f on the probability
of meeting a marked and a full basis respectively.
The first distribution in the [checker](cap_thirty.py) gives

    a = 0.845644,       f = 0.815054.

At four or more marked bases this gives expectation at
least 4a + 2f = 5.012684.

At three marked and three full bases the same uniform
bounds would give just 4.982094. Use the extra information
that there are only **three** full bases. For each of them
record a small interval for the largest of its three squared
heights. Write u,v,w for these interval classes and f(u)
for the improved lower bound on that class.

The certificate consists of eleven distributions. For all
triples of classes the checker verifies

    max (3a + f(u) + f(v) + f(w)) ≥ 5.000351,

where the maximum is over the distributions. Thus one may
choose the latitude distribution after seeing the three
classes, and at least one of its latitudes alone attains
the same lower bound on the fraction of successful
azimuths.

The distributions were found by linear programming. Start
with one candidate and locate the triple with the lowest
certified maximum. For this triple maximise its bound
over a distribution and four scalar variables giving the
lower bounds on its marked and three full probabilities.
Each possible height combination contributes a linear
inequality for one of the variables. One can add the
most violated inequalities at each iteration, then round
the resulting distribution to integer weights. Only the
rounded weights are needed for verification.

## 3. Integer verification

Run `python3 -B cap_thirty.py` here with assertions enabled.
All verification uses integer arithmetic.

    first pair and full scores 845644 815054
    profiles 171 minimal 101
    worst total 5000351

Use height index i = ⌊4096c⌋. On each bin the maximum of
either ratio inside (1) occurs at an endpoint, allowing
an infinite endpoint at c = 1. Indeed as a function of
s = √c its derivative has the sign of ρs ± t. The
checker uses the smaller arc score from the two endpoints
separately for each sign.

For the arc scores put M = 65536, S = 10¹². Enclose
S cos(kπ/M) by integers using half-angle square roots
and reflection. For an upper bound z on an argument of
acos, take the largest k up to M/2 with lower cosine
bound at least Sz. This gives the lower score k/M for
that term of (1). When z ≥ 1 use zero. To bound z
the square roots in the numerator are rounded upwards
or downwards according to their sign, and the positive
denominator downwards. See `scores` in the checker.

Take a distribution's weighted sum of the scores at
index i, giving a lower probability pᵢ. For a marked
basis minimise pᵢ+pⱼ over i+j ≤ 1024. For a full basis
with largest index k and smallest i we have

    4094 ≤ i+j+k ≤ 4096,
    max(0,4094−2k) ≤ i ≤ ⌊(4096−k)/2⌋.

Thus for each possible i add pᵢ+pₖ to the minimum pⱼ
over the three possible nonnegative j, dropping order
conditions on j. Round all resulting lower bounds down
to millionths. Group the largest indices k = 1365,…,4096
into 171 consecutive classes of at most 16 and take each
class minimum.

Each class supplies eleven lower bounds on a full basis.
One class can replace another whenever all its bounds
are no larger. Keep one of each minimal vector, leaving
101. The checker tests all unordered triples of these,
including repetitions.
