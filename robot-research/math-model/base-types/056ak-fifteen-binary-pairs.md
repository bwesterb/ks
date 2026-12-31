# One full triple and fifteen binary pairs always extend

**Theorem, with a small integer check.** Prescribe a real ray x
at one in dimension three. Require at most one selection on each
perpendicular pair, and exactly one on each of at most **sixteen**
listed orthogonal triples. Suppose at most one triple consists
entirely of active rays, meaning distinct from x and nonorthogonal
to it. Then a colouring exists.

This extends the hand proof [056aj](056aj-eleven-binary-pairs.md)
by four pairs. We use only the slope setup of
[056ah §1](056ah-one-full-triple.md). There is no order bound.

The new step is to count **angular records** along paths of forced
choices. As a path advances, keep just those steps setting a new
maximum in the direction needed to reach a contradiction. Steps
used by several starting choices are inefficient. In particular
two paths advancing in opposite directions can share at most one
record with those signs.

## 1. Two paths per root

Set x vertical. Drop triples through x and set horizontals to
zero. A triple containing a horizontal and missing x gives two
active choices. Write each active ray as (a,1) with a its planar
slope. Conflict means dot product −1 in the plane. The two
choices in a binary pair have slopes

    T,   S = −T/|T|²,       |T| ≥ 1.

Break ties arbitrarily. Repeated pairs may be dropped since a
slope determines its partner. Without a full triple, take every
short option S. Two such options could conflict only as opposite
unit vectors, already in the same pair.

Suppose x cannot be selected. There is one full triple, whose
three slopes we call roots. Thus there are at most B = 15 binary
pairs. Write

    h(r) = 1/(1+|r|²),      Σ_roots h(r) = 1.

The sum identity holds since h is squared overlap with x.

Order all long options T by nonincreasing length. Draw an edge
from a root or an earlier long option to T when the source
conflicts with its partner S. This makes T the planar orthogonal
projection of the source onto its own line. Include an identity
edge from a root if it equals T.

Fix a root r. Some two vertices among r and the long options
reachable from it must conflict. Otherwise select all these
vertices and use the short option of each remaining pair. A
conflict between a chosen long option and a new short one would
give an edge, since equality in the product bound on lengths for
a conflict would require that short option's own partner. A
conflict with r also gives an edge. This would meet every
requirement.

Keep one incoming edge per reachable long option from a reachable
source, giving a tree rooted at r. Lift the directions to real
angles, starting at zero at r and taking signed turns in
(−π/2,π/2). Each is a nonzero-vector projection. Choose two
conflicting vertices, allowing one to be the root. Write P for
the one with larger lifted angle and Q for the other. Put

    θ = arccos(1/(|P| |Q|)).

The difference of their lifted angles is at least π−θ since
P·Q = −1.

## 2. Record counts and angular intervals

On the path to P mark each strict new maximum of lifted angle,
starting with zero. These marks have sign +. On the path to Q
mark each strict new minimum, with sign −. A common initial
segment of the paths causes no duplication. No vertex can be
both a strict maximum and a strict minimum on its own route from
r. Let m be the number of marks for r.

Each mark gives a positive increment, the improvement over the
previous record of that sign. Its size is at most the absolute
turn on the incoming step. Thus all increments are below π/2.
Including θ as one further angle gives

    sum ≥ π,          product of cosines ≥ 1/|r|².                 (1)

Indeed the positive and negative records together span at least
the difference of the endpoint angles. The turn cosines along
each path telescope to the endpoint length divided by |r|.
Removing unmarked steps and reducing angles can only increase
the product. The extra factor cos θ cancels both endpoint lengths.
A step in the common prefix is originally counted twice, which
is allowed in this comparison.

In particular 2 ≤ m ≤ B. By concavity of log cos,

    h(r) ≤ cₘ = pₘ/(1+pₘ),       pₘ = cos(π/(m+1))^(m+1).         (2)

More precisely, suppose h(r) ≥ l. Define

    L = √((1−l)/l),       D(j,M) = j arccos(M^(−1/j)).

The j-th record of either sign has absolute lifted angle dⱼ in

    max(0, π−D(m+1−j,L²)) ≤ dⱼ ≤ D(j,L).                           (3)

For the upper bound use the first j increments on that arm.
Their sum is dⱼ and their cosine product is at least the length
of the marked vector divided by |r|, hence at least 1/L. For
the lower bound the other m+1−j angles of (1) sum to at least
π−dⱼ and have cosine product at least 1/L². Apply the same
concavity in both cases.

## 3. How often can two roots share marks?

Write a,b,c for the roots, ordered by nondecreasing mark count.
Orient the plane so that a,b,c occur in positive cyclic order.
The gaps between consecutive roots are strictly between π/2 and
π. Indeed every pair has negative dot product, so the three
directions cannot fit in a closed semicircle.

Consider two consecutive roots, say a,b. Put

    R = |a| |b|,       β = arccos(−1/R),      γ = 2π−β.

Here β is the positive turn from a to b. In each of the two
trees the marked vectors on either single arm occur in increasing
order in the **same global list of long options**. Write dₐ,d_b
for the absolute lifted angles of a common mark in the respective
trees.

**Opposite signs.** For a mark shared with signs + at a and −
at b, we have dₐ+d_b congruent to β modulo 2π. For − at a and
+ at b the sum is congruent to γ. In either case it is exactly
the indicated value.

To check the last statement, the two sets of record increments
up to that mark have cosine product at least 1/R. By (2) both
heights and the third height are below M = .424. Thus

    R² = 1 + h(c)/(h(a)h(b)) ≤ 1 + 1/(1−2M) < 2.76².

Here h(a)h(b) ≥ M(1−2M) follows from expanding
(M−h(a))(M−h(b)) ≥ 0. Using −2 log cos t ≥ t² and at most
30 increments, Cauchy–Schwarz gives

    (dₐ+d_b)² ≤ 60 log R < 60·1.02 < (5π/2)².

For example exp(1.02) > 2.76 by the series through degree five.
This excludes any extra revolution.

There is consequently **at most one** common mark for each of
the two opposite-sign patterns. Two would give a strict increase
of both distances in global order, contradicting their fixed sum.
To allow even one, the upper bounds (3) at the ends of the two
relevant arms must add up to at least β or γ respectively.

**Equal signs.** When both signs are +, either dₐ ≥ β+d_b or
d_b ≥ γ+dₐ by congruence. For two − signs interchange a and b
in these inequalities. In each case call the root with greater
distance the leader. Fix the sign and leader, and let g be the
corresponding gap β or γ.

Scan the leader's records in order, starting with count k = 0.
At each record, increment k if the follower has a (k+1)-st
record of that sign and

    leader upper bound ≥ g + lower bound at follower record k+1.

This gives an upper bound on the number of matches with that
leader. Indeed to exceed the previous bound k the current record
must match at least the (k+1)-st follower record by global order.
The follower lower bounds may be replaced by their prefix maxima.
We can also precompute k using the maximum possible follower
arm length and then cap it at the actual length.

## 4. Checking the counts

Let mᵢ be the mark counts and pᵢ their positive parts. For each
of the three consecutive pairs ij, sum the six bounds in §3,
two for opposite signs and four for equal signs with specified
leader. Call this sum Uᵢⱼ. The following conditions are necessary,

    mᵢ+mⱼ ≤ B+Uᵢⱼ,           m₁+m₂+m₃ ≤ B+U₁₂+U₂₃+U₃₁.             (4)

Indeed the union of the marked options has size at most B.
A mark common to all three roots only weakens the second test
since it contributes three pairwise intersections.

Run [angular_records.cpp](angular_records.cpp) with assertions
and signed 128-bit integer support.

    g++ -std=c++20 -O3 angular_records.cpp -o /tmp/ks-records
    /tmp/ks-records

The program checks each 2 ≤ m₁ ≤ m₂ ≤ m₃ ≤ 15. Start with height
upper bounds uᵢ from (2) and set lᵢ = 1−uⱼ−uₖ. Drop boxes where
the upper bounds sum to less than one. In each remaining box
use (3) with the lower heights, and lower bounds on β and γ
obtained respectively at both lower and both upper heights.
This works because R decreases in both heights, β decreases with
R, and γ increases with R. Test (4) for all 0 ≤ pᵢ ≤ mᵢ. If
any choice survives, let e = Σuᵢ−1 and try three smaller boxes,
each lowering a different uᵢ by e/3 rounded down. These cover
all possibilities since at least one height has slack ≥ e/3.

Heights and angles use units of 10⁻⁶. The program uses
3.141592 < π < 3.141600. To bound arccos((p/q)^(1/k)) from
above, bisect the interval from 0 to 1.570800. Only reduce the
upper end if the cosine raised to k has certified upper bound
below p/q. Cosines use the Taylor upper polynomial through
degree eight, with bounds on consecutive terms by the ratio of
their magnitudes. Negative cosine values can be replaced by
zero for these comparisons with positive target cosines.
Use units of 10⁻⁹ and round powers upward. For γ use

    γ = 3π/2−arccos(√(1−1/R²)).

The code asserts the counts and aborts on a surviving box at
depth 20 or below the subdivision resolution. In fact **10,464
boxes** are tested, with maximum depth **six** and none left.
This proves the theorem.
