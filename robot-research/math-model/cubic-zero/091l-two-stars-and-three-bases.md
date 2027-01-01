# Two stars and three further bases with a positive height margin

Use real rays in dimension three. Fix a ray X and two distinct
rays A,B in X⊥. Call |X·v|² for unit representatives the
height of v.

**Theorem, computer-assisted.** Suppose every listed orthogonal
triple except at most three contains X, A or B. Require all
perpendicular pairs, allowing other geometric triples to be
unlisted. There is an independent selection containing X
and meeting all listed triples in which **every selected ray
has height strictly greater than 1/30**.

If at least one exceptional triple is present, one may
additionally prescribe any slot of maximum height among all
the exceptional triples.

There is no bound on the number of rays or triples. The
ingredient beyond the hand proof for two exceptional triples
in [091j](091j-two-stars-and-two-bases.md) is a covering of
nine real parameters. These describe just a highest slot,
two more frames and the angle between the stars.

## 1. Immediate applications

* In any list forbidding X at one, there are at least
  **four** triples missing X,A,B. This applies in particular
  in a KS family, with A,B arbitrary distinct rays and X
  their common perpendicular, even if X is external.
* In fact at least four such triples have **all three heights
  less than 29/30**. Remove the triples with some slot of
  height at least 29/30. If only three exceptions remain,
  use the theorem, and then add every slot of height at least
  29/30. These additions are independent and cannot conflict
  with any earlier choice by the sum-of-squares bound.
* Suppose T bases miss X, and every horizontal neighbour
  of X used in these bases belongs to {A,B}. Then a forced
  zero at X needs at least four full bases, meaning bases
  of three active rays nonorthogonal to X. For example, with
  T = 10 the cases of seven or eight pair contexts in two
  planes are both excluded, regardless of the number of rays.

The second application is a cap bound as in
[027e](../zero-arcs/027e-propagating-margins.md), here with
two unrestricted stars. One may simultaneously require
all rays of height at most 1/30 to be zero.

## 2. Conditions for extending a list of prescriptions

Drop repetitions and all bases through X. The remaining
bases through A and B give two disjoint stars as in 091j §1.
Let U,V be horizontal unit directions in A⊥ and B⊥,
respectively, chosen with p = U·V ≥ 0. Write

    p = cos(2θ),          0 ≤ θ ≤ π/4.

In X⊥ take azimuths −θ and θ for U,V. Write a prescribed
ray r of height c > 0, oriented towards X, as

    r = √c X + √(1−c) d(φ),

where d(φ) is the horizontal unit direction of azimuth φ.
For c = 1 use arbitrary φ. Put

    w = √(c/(1−c)),     u = cos(φ+θ),      v = cos(φ−θ),

taking w infinite for X. For each pair of prescriptions
rᵢ,rⱼ, **including equal indices**, require

    wᵢwⱼ > max(0, −cos(φᵢ−φⱼ),
                    −uᵢuⱼ, −vᵢvⱼ, −p uᵢvⱼ, −p vᵢuⱼ).             (1)

These conditions suffice for a common extension. The first
cosine comparison ensures positive inner product. The four
others ensure that all leaves forced by one prescription
are compatible with each other prescription, including
itself. Indeed for rᵢ different from X start with

    X + d(φᵢ)/wᵢ.

After a first projection to A⊥, the ray becomes X+(uᵢ/wᵢ)U.
Successive projections alternating between the two planes
give horizontal components pᵐ(uᵢ/wᵢ)W, with W = U or V
according as m is even or odd. The inner product with the
similarly rescaled rⱼ is strictly positive by (1). The
first projection to B⊥ is covered by symmetry.

As in 091j, a star path is coloured by a cut between an
initial segment of negative leaves and a final segment of
positive leaves. Excluding a leaf forces its partner and
then a sequence of projections, giving a lower or upper
bound on the cut. Inconsistent bounds would make one of
these propagated leaves perpendicular to a prescription.
Hence all bounds are consistent, including when a prescribed
ray is itself a leaf.

The leaf choices can preserve any strict height margin
below 1/2 achieved by all the prescriptions. On each path
the highest leaves alone give a valid cut. Indeed the
positive slope parameters tᵢ in 091j decrease along the
path. Take the negative leaf for tᵢ ≥ 1 and the positive
one thereafter. Move that cut as little as possible into
the allowed interval. Every changed choice is forced by a
prescription, and projection to a plane through X preserves
the X component while weakly decreasing the norm.

## 3. Nine parameters

It remains to prescribe one slot per exceptional frame,
of height greater than 1/30, satisfying (1). When there
are no exceptions use just the highest leaves. Otherwise
repeat frames if necessary to have three.

Choose a slot f of largest height F among the three frames,
so F ≥ 1/3. It satisfies (1) with itself. Indeed w² ≥ 1/2,
while −p uv ≤ p(1−p)/2 ≤ 1/8 by the product formula for
cosines. Only f is needed from its own frame. For the other
two frames let G,H be their respective maximum heights,
ordered so that

    1/3 ≤ H ≤ G ≤ F ≤ 1.

Simultaneously negating U,V and interchanging them preserve
all tests. Thus we may assume the azimuth of f in [0,π/2].

To describe the frame with maximum height G choose the
azimuth φ of a highest slot, in [0,2π]. Let d = d(φ) and
let e be its positive quarter turn. Up to signs and ordering
the frame has the form

    a = √G X + √(1−G) d,
    b = cos β Y + sin β e,
    c = sin β Y − cos β e,      Y = √(1−G) X − √G d,

with 0 ≤ β ≤ π/2. Indeed the unordered perpendicular pair
in the plane of Y,e always has a member in the closed
positive quadrant. Thus b,c have heights

    (1−G) cos² β,               (1−G) sin² β,

and azimuths

    φ + π/2 + T(G,π/2−β),       φ − π/2 − T(G,β),
    T(G,x) = arctan(√G tan x).

Use the continuous endpoint value T(G,π/2) = π/2. The
same formulas with H give the third frame. Thus the
parameters are θ, F and the azimuth of f, then three
parameters each for the other two frames.

For every allowed parameter choice the check below finds
a suitable slot from each of these other frames. With f
they satisfy (1), proving the claim by §2.

## 4. Checking the covering

In this directory run the [driver](star_margin.py) with
assertions enabled and a C++20 compiler supporting signed
128-bit integers.

    python3 -B star_margin.py

The [checker](star_margin.cpp) covers a product of nine
closed intervals. At each node tighten the maximum height
ranges using the ordering in §3. Prune impossible orders,
including a lower bound for either other slot of a frame
exceeding the upper bound for its highest slot.

For each of the two remaining frames, retain every slot for
which the lower height bound exceeds 1/30 and (1) holds
throughout the box with itself and f. If some pair of retained
slots across the frames satisfies (1) throughout the box,
the box is proved. Otherwise bisect an interval, including
the midpoint on both sides. A terminal box must be proved
or pruned, with any unresolved case stopping the checker.

### Integer enclosures

Use N = 2048 ticks per quarter turn, and index the maximum
heights by (N+2k)/(3N) for k from 0 to N. An interval of
indices includes all intermediate real values. The scaled
widths used for bisection are four times the index width
for each height, and three times the tick width for each
angle. Choose the first widest interval in the order F,θ,
azimuth of f, then the two triples of parameters in order
of decreasing maximum height, each with the maximum first,
β second and the leading azimuth last.

Use scale Q = 2²⁰ for trigonometric values and heights. The
driver bounds cosine at each tick of the first quadrant by
[enclosures.py](../enclosures.py). The checker reflects into
this quadrant and uses the two endpoints and any intervening
extrema for each interval. For T(G,x), monotone in both
arguments, find lower and upper tick bounds at the appropriate
corners. To certify that angle t is below T compare

    sin² t cos² x ≤ G cos² t sin² x

using upper bounds on the left and lower bounds on the right.
Reverse the comparison and rounding for an upper bound.
These tests use nonnegative factors and products at most Q⁵.
The remaining products fit in signed 64 bits.

Given a lower bound h/Q on height, bound Qw from below by
the integer square root of the floor of hQ²/(Q−h). For
h = Q use 2³⁰ as a finite lower bound. Products of these
lower bounds greater than Q² settle (1) immediately. In all
other cases compare in units of Q² or Q³, taking the upper
bound for p in each nonnegative cost term. The maximum over
zero and two opposite corners bounds the positive part of
a negated product of two intervals.

The run gives

    nodes 92809377 passed 39363524 pruned 7041165 depth 83

with no inconclusive boxes.
