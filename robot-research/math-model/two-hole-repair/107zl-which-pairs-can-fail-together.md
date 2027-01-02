# Which pairs of bases can fail together?

Take t listed bases of distinct real rays in dimension three,
all omitting a given ray u. A selection containing u is
**coherent** if orienting its members towards u makes all
pairwise inner products strictly positive. Such a selection
is independent. We may also require any bases through u.
We impose all perpendicularities.

**Theorem, finite rational certificate.** There is a
distribution on coherent selections containing u with

    Pr(x selected) ≥ κ (u·x)²,        κ = 4327/5000 = 0.8654,

using unit representatives. This improves the spectral
constant of [107zk](107zk-rotating-sectors.md) as well.
Its hand proof gave more than 6/7. Both constructions give
coherence.

Suppose **every coherent selection containing u misses at
least two** of the t bases. On those t bases make a graph H
by joining B,C if some coherent selection containing u
misses exactly B and C.

* Necessarily t ≥ 15, already by 107zk.
* At **t = 15**, H has a **spanning collection of disjoint
  edges and odd cycles**. In particular at least one odd
  cycle is needed. There is a distribution on coherent
  selections each missing exactly two bases, with every
  basis equally likely to be missed.
* At **t = 16** and **t = 17**, at least thirteen and
  eleven vertices respectively can be covered in this way.

The fifteen-base conclusion applies, for example, if in a
sixteen-base KS family some private ray is in no selection
meeting all but one. It need not apply to a private ray with
a one-miss extension.

## 1. Counting losses and using Hall's theorem

Write δ = 1−κ = 673/5000. Each listed basis has probability
at most δ of being missed, by summing the three disjoint
selection events and using the orthonormality identity.
Let M be the number of misses. At M ≥ 2 always,

    Pr(M=2) ≥ 3−E M ≥ 3−tδ.

For any vertex set U of H let N(U) denote all its neighbours,
including vertices of U when adjacent within U. Assign
the price

    (1+[B in N(U)]−[B in U])/2

to B. Prices are nonnegative and every edge has total price
at least one. Thus

    3−tδ ≤ Pr(M=2) ≤ δ (t−|U|+|N(U)|)/2.

Consequently d = max_U (|U|−|N(U)|) ≤ 3t−45 by integrality.
At t = 15, d = 0. Hall's theorem on the two copies of H gives
a permutation sending every vertex to a neighbour. Its cycles
of even length can be split into disjoint edges. This is the
usual criterion for a fractional perfect matching.

To get the stated distribution choose a uniform vertex B and
use a witness for B and its image. Each basis is missed with
probability 2/15. At larger t the maximum bipartite matching
has size t−d. Its directed edges on H give paths and cycles,
with indegree and outdegree at most one. A path of j edges can
cover at least j vertices by alternate edges. Hence at least
45−2t vertices are covered as claimed.

A related count holds when every coherent selection containing
u misses **at least one** basis. At t ≤ 14, the probability of
exactly one miss is at least 2−tδ. Since each basis costs at
most δ, there are at least **15−t different possible single
misses**. The hand constant of 107zk suffices here too.

## 2. A finite mixture of sectors

Use the height coordinate v and azimuth of
[107zk §1](107zk-rotating-sectors.md#1-the-azimuth-of-a-forbidden-pair).
Always include u, exclude u⊥ and write the remaining rays
with positive dot product with u. Then

    (u·x)² = z(v) = 1/(1+exp(−2v)),
    Q(r) = 1/2 + asin(exp r)/π,             r ≤ 0.

A sector with fraction f(v) uses an azimuth interval of
half-width π f(v) centred at a uniform azimuth, the same
centre for all heights. It suffices that 0 ≤ f ≤ 1 and

    f(v)+f(w) ≤ Q(v+w)                                     (1)

whenever both are positive and v+w ≤ 0. Indeed then two
selected rays have azimuth difference strictly smaller
than the angle for perpendicularity, so have positive inner
product. For v+w > 0 even opposite azimuths work.

Take h = 1/16. The first line of
[sector_lengths.txt](sector_lengths.txt) gives the number 64
of rows, a nominal weight scale and the weight of an additional
constant sector f = 1/4. Each row i = 1,…,64 gives a weight
pᵢ followed by 2i+1 integers aᵢⱼ in order j = −i,…,i. Its
fraction fᵢ(jh) is aᵢⱼ/pᵢ. Interpolate linearly between these
knots. Use zero strictly to the left of −ih and one strictly
to the right of ih. Normalize the mixture by the actual total
weight **100000000031** including the constant sector.

A linear program supplied candidate lengths by maximizing
the common marginal ratio with the constraints below.
The proof only checks these integers. Run

    python3 -B sector_mix.py

with [sector_mix.py](sector_mix.py). It uses standard Python
integer and rational arithmetic, checking **93,664 pairs**
and obtaining a lower bound of **865458 millionths** before
rounding down to κ.

## 3. Verifying all heights

To check (1), subdivide [−128h,0] at multiples of h. On
each piece use the tangent to the convex Q at its midpoint.
At a knot use the lesser of the incident tangent values,
rounded down. The linear interpolant of this knot table
remains below Q. For each row i it now suffices to check

    aᵢⱼ + aᵢₖ ≤ pᵢ times the lower entry at (j+k)h

for −i ≤ j ≤ k ≤ i and j+k ≤ 0. In each grid square of
(v,w), split along the diagonal where v+w crosses a knot.
All three terms are affine on each resulting triangle,
and its vertices are grid points. The exterior range with
one height strictly above ih can only pair with a height
strictly below −ih in (1). The constant sector satisfies
(1) since Q ≥ 1/2.

Here are the rounding details. At midpoint v use the
exponential Taylor sums through powers 63 and 64 as lower
and upper bounds on exp v. For negative arguments here the
alternating tails decrease in absolute value. Round outwards
in units of 10⁻¹⁴. For asin at the lower endpoint take 512
terms of its positive power series rounded down at each step.
The ratio from term j−1 to term j at argument x is

    (2j−1)² x² / (2j(2j+1)).

Use integer square roots on the squared value to bound
exp(v)/√(1−exp(2v)) in both directions. Add or subtract
h/2 times this slope before dividing by π. The numerator is
positive, so π < 355/113 gives the needed lower bound.

For the marginal inequality take the weighted sum of the
fractions at each knot jh, dropping the contribution from
a row starting at that knot. This accounts for the lower
one-sided limit. At the end of a row the interior value is
already the lesser. Thus linear interpolation of these lower
entries bounds the mixture from below everywhere between the
knots. Divide by the total weight.

Use upper entries for z at the same knots from the exponential
lower Taylor sum at −2jh. On the nonnegative side add h²/16
to each entry, including zero. Indeed z is convex on the
negative side, and everywhere

    |z″| = 4z(1−z)|1−2z| ≤ 2/(3√3) < 1/2.

The error of linear interpolation above zero is therefore
at most h²/16. Comparing the tables at the knots proves the
marginal bound throughout. Below the first knot use the
constant sector alone and monotonicity of z. Above the last
knot use z ≤ 1 and all the nonconstant sectors at fraction one.

The argument proves a necessary condition on failures at
fifteen bases off u. It does not show whether an obstruction
with the spanning collection in §1 exists.
