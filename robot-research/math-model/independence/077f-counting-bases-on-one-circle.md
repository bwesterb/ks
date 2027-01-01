# Counting bases hit in the single-circle average

The independent ten of [077e](077e-ten-out-of-thirty.md)
could in principle consist entirely of rays occurring once.
Here is a version that directly counts how many bases are hit.
The formula for the local average is exact, with arbitrary
integer weights and no bound on multiplicities. Section 4
uses it to improve **27 upper bounds on local failure
probabilities** from [046f](../winner-backup/046f-both-mates-and-high-rays.md).
These improvements alone give no new bound on the minimum
size of a KS family.

Take finitely many distinct real rays in dimension three,
with all perpendicular pairs imposed. Let α(w) denote the
maximum weight of a set containing no perpendicular pair.
Write y ~ x for perpendicular rays. Give x a positive
integer weight wₓ. Zero-weight rays may be dropped.

**Theorem, by hand.** At x put r = wₓ. List its neighbours
around the projective circle in x⊥ of circumference π, writing
y exactly min(r,wᵧ) times. Let nₓ be the length of this list.
If nₓ ≥ r, let tᵢ be the forward distance from entry i to
entry i+r, unwrapping the circle. Use zero distance between
copies at one position and a whole turn for i to i+nₓ. Put

    f(t) = (2/π) asin(sin(t/2)/√2),
    Lₓ = Σᵢ f(tᵢ)       if nₓ ≥ r,       Lₓ = nₓ/2 otherwise.

Then

    α(w) ≥ Σₓ (wₓ − Lₓ).                                         (1)

If wₓ counts the listed bases containing x, any independent
selection has weight precisely the number of bases it hits.
The weight sum is three times the number of bases. Hence
uncolourability requires

    1 ≤ Σₓ (Lₓ − 2wₓ/3).                                         (2)

The circle of x contains wₓ disjoint mate pairs. All tᵢ are
then at most π/2. For unit weights (1) is the original
angular winner bound. The improvement in the selection rule
is visible when a ray in two bases loses to just one private
neighbour. It still earns one unit.

## 1. An order inequality

For any strict order call earlier vertices stronger. Put

    sₓ = (wₓ − Σ_{y ~ x stronger} wᵧ)₊.

Process from strongest to weakest. Whenever sₓ > 0, select x
and evict any already selected neighbours. The weight gain
is at least sₓ. This proves α(w) ≥ Σ sₓ.

One may further improve this deterministic calculation.
In the same order evaluate

    gₓ = (wₓ − Σ_{y ~ x stronger} gᵧ)₊.

In reverse order greedily select each x of positive gₓ
compatible with the rays already chosen. Every positive gᵧ
is counted in the weight of some selected ray. Indeed either
y itself is selected or it was refused because of a selected
weaker neighbour x, whose weight is gₓ plus all stronger
neighbours' g values. Thus

    α(w) ≥ Σ gₓ ≥ Σ sₓ.

The circle formula uses the last of these sums.

## 2. Integrating a clipped count

Order the rays by decreasing |p·x| for a uniform unit vector
p and unit representatives. Ties are null. At fixed x write
h = |p·x|. Then h is uniform on [0,1] and the projected
direction on x⊥ is independent and uniform modulo π.

The positions beating x are precisely those in a moving arc
of length

    u = 2 acos(h/√(1−h²))   for h < 1/√2,      u = 0 otherwise.

The number r−sₓ counts entries in the arc, clipped at r.
Clipping allows each neighbour's repetitions to be capped
at r. If nₓ < r each entry contributes with probability 1/2
by symmetry. Otherwise count only the **last r** entries
in the arc, or all if fewer. Break ties between copies by
the order in the list. An entry i is counted when the right
end lies within u after i and before entry i+r. The measure
of these end positions is min(u,tᵢ). Therefore

    E(r−sₓ | h) = Σᵢ min(u,tᵢ)/π.

At t = 0 the expectation of min(u,t)/π is zero. Its
derivative for 0 < t < π is

    Pr(u > t)/π = cos(t/2)/(π√(1+cos²(t/2))) = f′(t).

This proves (1). In particular Σᵢ tᵢ = rπ and concavity
gives Lₓ ≤ nₓ f(rπ/nₓ). Keeping the individual mate
positions gives sharper bounds.

## 3. Simultaneous additions with weights

The comparison events in [077e §2](077e-ten-out-of-thirty.md)
can also be used. Assume the coverage hypothesis there.
For every admitted addition at x let y be its only stronger
neighbour and let z be the indicated stronger neighbour of y.
Multiply the probability of this event by

    [ min(wₓ,wᵧ) − (wᵧ−w_z)₊ ]₊.                                 (3)

The sum of these products can be **added to the right of (1)**.
The angular lower estimates in that note remain valid.

Indeed fix the pole. Keep only comparisons of positive
coefficient. The proposed additions are independent and
each has its unique comparison. Remove from the order all y
named by some retained comparison. No proposed x is removed,
since then it would be perpendicular to another proposed
addition. Recompute the s values. Each proposed x gains exactly
min(wₓ,wᵧ). Other surviving terms cannot decrease. A removed
term was at most (wᵧ−w_z)₊. Subtracting this cost separately
for every request to remove y suffices even if there are
repetitions. Use §1 on the remaining rays and integrate.

## 4. A bound on the raw failure probability

This application uses the same clipped count with different
local repetitions. Fix a ray x belonging to r listed bases.
Its 2r mates are paired at right angles. A blocker is a
neighbour outside the mates or a mate belonging to a second
listed basis. Write m for the former count and z for the
latter. Let Pₓ be the probability that x wins some basis
and loses to a blocker, using the order of §2.

On x⊥ list every mate once and every blocker once. Thus a
shared mate appears twice, an extra neighbour only once
regardless of multiplicity. There are 2r+m+z entries.
Form the tᵢ exactly as before. Then

    Pₓ ≤ Σᵢ f(tᵢ) − 2r/3.                                         (4)

To see this, let W be the number of bases won by x and b
the number of stronger blockers. Above height h = 1/√3
at most one mate per basis beats x. Thus the local s in
§2 with these repetitions is (W−b)₊. Below this height
every basis has a stronger mate and both sides are zero.
Consequently

    1_{W>0 and b>0} ≤ min(W,b) = W−s.

Now E W = r/3 and E s = r−Σ f(tᵢ). This proves (4)
without a restriction on extra neighbours. It is an upper
bound on the raw probability. When using reflection savings
that depend on a chosen price, recompute them for the new
price or keep the entire old inequality.

The equal-gap version is exactly C(r,m+z) of 046f before
rounding. The table gives improvements in units of 10⁻⁷.
A digit counts the shared mates in one of the bases through
x. List the digits in decreasing order. For example, 1111
means four bases with exactly one shared mate in each.

| Code | m | Upper price | Code | m | Upper price |
|:---|---:|---:|:---|---:|---:|
| 00 | 3 | 555519 | 1100 | 1 | 793524 |
| 10 | 1 | 382020 | 1110 | 0 | 785979 |
| 11 | 1 | 534725 | 1110 | 1 | 905701 |
| 100 | 1 | 508073 | 1111 | 0 | 872643 |
| 100 | 3 | 789691 | 00000 | 3 | 868066 |
| 110 | 2 | 781080 | 10000 | 1 | 636916 |
| 210 | 0 | 614176 | 10000 | 2 | 864734 |
| 210 | 1 | 769700 | 10000 | 3 | 1034575 |
| 220 | 0 | 764039 | 11000 | 1 | 861701 |
| 111 | 1 | 769700 | 11000 | 2 | 1031478 |
| 211 | 0 | 753938 | 11100 | 0 | 859402 |
| 0000 | 3 | 799801 | 11100 | 1 | 1019868 |
| 1000 | 1 | 585235 | 11110 | 0 | 984631 |
| 1000 | 2 | 796533 |  | |  |

For example the 1111 price decreases from 939749 to 872643.

## 5. A short tangent certificate for the table

Measure lengths in right angles for this section, so π/2
becomes 1. Erase the repetitions and extra neighbours for
a moment. The 2r mates split the circle into 2r sectors.
Sector i has the same length as sector i+r. The lengths
of the first r sectors add to 1.

Reinsert the extra neighbours. They subdivide each sector
into gaps. Repeated copies just introduce fixed zero gaps.
For any linear expression in the gap lengths a maximum is
attained by the following construction.

1. Pick two opposite sectors. Give both length 1 and all
   other sectors length zero.
2. In each chosen sector put the entire length into one gap.

Indeed, for given sector lengths maximise independently
inside each sector. Then maximise the linear combination
of the first r sector lengths on their simplex. All zero
lengths here are permitted for the upper bound.

For each choice let C be the set of indices i whose r-step
distance tᵢ uses one of the two chosen gaps. No such distance
uses both because the gaps are separated by at least r
entries in either direction. Thus the vector of normalised
distances is the indicator of C and |C| = 2r. The above
rule suffices to bound any linear functional of the tᵢ.

Now F(u) = f(πu/2) is concave. Choose arbitrary tangent
points qᵢ in [0,1] and let aᵢ,bᵢ be the intercept and
slope of the corresponding tangent. Hence

    Σᵢ f(tᵢ in radians) ≤ Σᵢ aᵢ + max_C Σ_{i∈C} bᵢ.

Run [weighted_circles.py](weighted_circles.py) with standard
Python and assertions enabled.

    python3 -B weighted_circles.py

The checker rotates the first mate of a basis having the
largest digit to the origin. It tries every permutation of
the remaining digits, both placements at each digit 1,
and every distribution of the m extra positions over the
2r sectors. It merges identical sets of columns C, checking
**3,376 patterns** in all.

Floating-point arithmetic proposes tangent points on a grid
of spacing 10⁻¹¹. The checker verifies the upper bound from
these rational points using only integer intervals with
directed rounding in [enclosures.py](../enclosures.py).
Neither optimality of the tangents nor the accuracy of the
proposal procedure is required.
