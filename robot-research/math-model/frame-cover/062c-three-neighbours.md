# The two bisectors and competing gap repairs

This solves [076, questions 8 and 9](../handoff/076-forty-pointed-problems.md).
Use a uniformly rotated orthonormal frame in real dimension three.
Give a unit ray label i if its absolute coordinate i exceeds c = 1/√2.
Otherwise call it a gap. All ties below have measure zero.

* Fix a basis x,y,z and a ray w in the plane of y,z. The chance
  that y,z,w have all three labels is **strictly largest at either
  bisector of y and z**. The maximum p is in
  **[0.03845457, 0.03850967]**. In the event counted, x is
  automatically a gap.
* With two further rays in that plane, the sharp chance that y,z
  are labelled and at least one further ray has the missing label
  is **2p**, attained by using both bisectors.
* For a perpendicular pair, the chance q of **two gaps with the
  same largest absolute coordinate index** lies in
  **[0.00680846, 0.00683267]**. Without the matching-index test the
  chance G of two gaps lies in **[0.01294868, 0.01295530]**.

Section 4 uses these constants in two whole-system inequalities.
The first allows for competition between repairs. Its bound for
a degree-three ray is **0.057943** per ray instead of the full
gap probability g = 3/√2 − 2 = 0.12132034… . There is no assumption
of independence between the events at different rays.

## 1. The spin integral

Change signs to write w = y cos θ + z sin θ with 0 ≤ θ ≤ π/2.
Prescribe labels 1,2,3 in that order to y,z,w, then multiply by
six. Put

    d = |x₃|,  a = |y₃| = √(1−d²) cos φ,  b = |z₃| = √(1−d²) sin φ.

Here d is uniform on [0,1] and independently φ is uniform on
[0,π/2], by the area element on the sphere. We need d,a,b < c.
The signs of y₃ and z₃ must agree, with probability 1/2, since
otherwise the absolute third coordinate of w cannot exceed c.
The remaining test at w is

    √(1−d²) cos(φ−θ) > c.                                       (1)

The last rotation, about axis 3, is uniform modulo π. Define

    A(s) = atan √(1−2s²) = acos(c/√(1−s²))    for 0 ≤ s < c,
    A(s) = 0                                   for s ≥ c,
    γ = atan(ab/d),
    L(U,V,h) = max(0, min(2U,2V,U+V−h)).

For labels 1 and 2 on y and z the allowed spin intervals have
half-widths A(a),A(b). Their centres are separated by γ modulo π.
Indeed the projections have absolute dot product ab and absolute
determinant d, and the target axes are at right angles. As the
half-widths are at most π/4, the intersection has length
L(A(a),A(b),γ). Thus the probability in question is

    (6/π²) ∫₀ᶜ ∫₀^{π/2} L(A(a),A(b),γ) [condition (1)] dφ dd.     (2)

The label classes are independent sets by the projection bound
on a perpendicular pair. In particular three distinct labels on
neighbours of x exclude every label at x.

## 2. Why the 45° angle is optimal

For each d in (0,c), the overlap in (2) is symmetric about π/4
and nondecreasing up to that point. Here is the derivative check,
including the effect of the moving interval centres.

On the first half let u = a² ≥ v = b², so u+v = 1−d² and u
decreases with φ. The overlap vanishes when u ≥ 1/2. Otherwise
the smaller half-width A(a) increases with φ. To check that
A(a)+A(b)−γ also increases, differentiate with respect to u at
fixed u+v. The desired nonpositive derivative is equivalent to

    (1−v)/√(1−2u) − (1−u)/√(1−2v) ≥ (u−v)d/√(uv).

Put R = √(1−2u), S = √(1−2v). Then R²+S² = 2d². On cancelling
(S−R)/2 when u > v, the test becomes

    (1+2d²+RS) √(uv) ≥ d(R+S) RS.

It holds strictly since 2√(uv) = √(1−2d²+R²S²) ≥ RS and
2d(R+S) ≤ 4d² ≤ 1+2d². Thus the overlap increases strictly
where positive on the first half.

Condition (1) takes an interval of fixed length centred at θ,
possibly clipped by the endpoints. Integrating a symmetric peak
over it gives the maximum at π/4. The maximum is strict since for
d approaching c from below the interval shrinks to its centre
and the peak is positive and strictly higher than at any fixed
other angle. For two bisectors the two events are disjoint,
because perpendicular rays cannot take the same label. The union
bound therefore gives the sharp second assertion.

At the maximum a+b > 1 is the test in (1). By
[062 §1](062-three-missing-labels.md), two labelled mates and
an absent label 3 in their basis require d > √2−1. This also
follows by checking when the central overlap is positive.

## 3. Two gaps

Use y,z with their common normal x as above. For both y and z
to have largest coordinate 3 and be gaps we need a,b < c.
The two remaining coordinates of y must both be smaller than a
in absolute value. Thus the allowed spins are centred on the
diagonals, with period π/2 and half-width

    M(s) = 0                                  for s ≤ 1/√3,
    M(s) = π/4 − atan √(1/s²−2)              for 1/√3 < s < c,
    M(s) = π/4                                for s ≥ c.

Use M(a) for y and M(b) for z. Their centres differ by ±γ modulo
π/2, so the intersection within one period has length

    H = L(M(a),M(b),γ) + L(M(a),M(b),π/2−γ).

There is no sign condition this time. Multiplying by three
possible largest indices and folding the φ range in half gives

    q = (24/π²) ∫₀¹ ∫₀^{π/4} H [a<c] dφ dd.                      (3)

Two related probabilities take only a single integral. Let P
count y a gap and z labelled with the index of the largest
coordinate of y. Condition on s = |y₃|. For s < c the chance of
a gap at y is 1−4A(s)/π, and of a gap with largest index 3
is 4M(s)/π. Independently of the spin of y, z has probability
2A(s)/π to carry label 3. Hence

    P = (24/π²) ∫₀ᶜ M(s) A(s) ds,
    G = g − (12/π²) ∫₀ᶜ (π/2−2A(s)) A(s) ds.

The enclosure for P is [0.02167577, 0.02167752]. Consequently
the probability of coincident largest indices without any gap
condition is 2P+q, between 0.05016000 and 0.05018771.

## 4. Two consequences for uncolourable systems

Let r(x) count the required bases at x. Discard rays in no required
basis. Let d(x) count **all** perpendicular neighbours among the
remaining rays. Use the following costs.

| Neighbours of x | Upper cost C(x) |
|---|---:|
| two | 0 |
| three | p + 3G/2 ≤ 0.057943 |
| four, two perpendicular pairs | 2p + 2G ≤ 0.102930 |
| four, only one perpendicular pair | 2p + 3G ≤ 0.115886 |
| five or more | g |

Then uncolourability implies

    3 ≤ Σ_x min(3,r(x)) C(x).                                   (4)

Keep the cap labels, then process the gaps in a uniformly random
order. Assign each a label absent from its neighbours if possible,
leaving it unlabelled otherwise. This maintains proper labelling on
the assigned rays. If uncolourable, every class misses a required
basis. In each basis precisely as many labels are missing as rays
are unlabelled. Thus there are at least three unlabelled incidences
even with each ray's contribution truncated at three.

For degree three, failure at x requires either all three labels
originally present among its neighbours or some neighbour which
was a gap processed before x. The latter costs at most G/2 per
edge, since both ends were gaps. For degree four with only one
perpendicular pair y,z charge the full G for each of y,z starting
as a gap. When both are labelled we need one of two further
neighbours to supply their missing label, costing p for each
original label or G/2 for each earlier repair.

For two perpendicular pairs let k be the number of neighbours
starting as gaps and J the number of triples of neighbours
carrying all three original labels. Conditional on the frame with
x a gap, the probability of failure is at most (J+k)/2. This
is immediate for k ≥ 2. At k = 0 failure requires J = 2.
At k = 1 either J = 1 or failure needs the lone neighbouring gap
processed first. Every triple contains a perpendicular pair,
so averaging gives the fourth-degree bound 2p+2G. This proves (4).

Secondly, labelling **every** ray by its largest index gives

    3 ≤ (2P+q) Σ_{x⊥y} min(r(x),r(y)).                            (5)

Indeed remove the lighter endpoint of each equal-label pair,
breaking ties arbitrarily. The surviving labelling is proper,
and the lost incidence count is at most the sum of those weights.
Take expectations. In particular the integer sum in (5) is at
least 60. These inequalities are necessary conditions. Neither
alone gives a lower bound of 31 rays.

## 5. Integer checks

Run in this directory

    g++ -O3 -std=c++20 gap_angles.cpp -o /tmp/gap_angles
    /tmp/gap_angles

The [checker](gap_angles.cpp) prints endpoints in units of 10⁻⁸.

    P 2167577 2167752
    G 1294868 1295530
    8 3845457 3850967
    9 680846 683267

For (2) at the maximum, fold the angle in half, giving coefficient
12/π². In both (2) and (3) substitute t = tan φ in [0,1] with
weight 1/(1+t²). Use square grids in d,t of step 1/16384 and
1/32768 respectively. The squared coordinates are
a² = (1−d²)/(1+t²), b² = a²t². In (2) the overlap increases in
both variables up to the d cutoff, by §2 and direct monotonicity
in d. A cell straddling that cutoff can still use the upper right
corner for an upper bound by increasing t first. The test a+b > 1
decreases in d and increases in t. For (3), a decreases in both
variables, b and γ increase in t and decrease in d. Enclose the
two summands separately, also checking a < c. For P,G bound the
two monotone factors separately on intervals of length 2⁻²⁰.

Angles use units of 2⁻³⁶ radians. For arguments up to 1/2 use
twenty terms of the alternating series for atan. The scaled odd
powers are rounded down after each multiplication, giving errors
below 2 by induction. Each term therefore costs less than 3 units
and the tail less than 1. Allow 64 in total. Machin's identity
for π/4 costs 320, so a table entry at i/2¹⁸ costs at most 384
after reducing about π/4. The table cell adds at most 2⁻¹⁸ radians
by the derivative bound. All table indices, including the square
root indices, are certified by integer comparisons. The floating
point estimate merely starts the search for an index. The sums
round outwards and use 128-bit intermediates.
