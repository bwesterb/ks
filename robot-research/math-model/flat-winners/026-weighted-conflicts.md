# Four bow-ties and three loose bases require 33 extra pairs

**Theorem.** Suppose a real three-dimensional uncolourable family has
exactly eleven bases. Count all orthogonalities and all bases in the
union. Suppose the bases are disjoint bow-ties and loose bases, with
w shared rays called centres. Each bow-tie consists of two bases with
one common ray and four private rays called wings. Write E for the
number of orthogonal pairs in no base.

* For w = 4, covering 29 rays, **E ≥ 33**. If E = 33 the extra degrees
  of the four centres are all three, or they are 2,3,3,3 with the
  degree-two centre perpendicular to a degree-three centre.
* For w = 5, covering 28 rays, **E ≥ 34**. This conditional result uses
  no search bound on the number of rays.

The first case is [line 7](../flat-data/flat11.txt#L7). Together with
[021](../transversals/021-matching-extra-ends.md) it gives 33 ≤ E ≤ 38,
improving the 32 of [011](../twelve-bases/011-bowtie-bound.md).
The proof uses the usual winner selection. Its new ingredient is that
when two selected rays are perpendicular, one can **weight their
strengths differently to decide who pays**.

## Which centres to protect

At each ray write m for the number of extra neighbours, q for the
centres among them and z for the number of centre mates in its bases.
Set k = m+q+z. For centres and loose rays z = 0, for wings z = 1.
By [rule 1′](../../notebook/22-colouring-rules.md), a centre has k ≤ 4.
By rule 2 and the count in 021, the two ends of an extra pair have
k values summing to at most seven. These steps use the full base list.

A centre with m = 4 has only private extra neighbours. At most 11−2w
of them are in loose bases since a missing base cannot contain two
neighbours. Each other one is a wing of k ≤ 3, hence m = q = 1.
All these deficient wings are distinct, even across centres.

Protect every centre with m = 3 and q = 0. If a centre with m = 3
has an extra centre neighbour, the latter has k ≤ 3 and so m ≤ 2 and
q = 1. Thus at least

    h = max(0, number of threes − number of twos − number of ones)

of the centres are protected, counting their extra degrees.

## Paying for conflicts

Choose a uniform unit direction p. The strength of a ray x is |p·x|
for a unit representative. In each base its strongest ray wins.
Select every centre winning at least once, then the private winners
in the remaining bases. This meets each base once. There must be a
selected extra pair. For the comparison in that pair only, multiply
the strength of a protected centre by 1037/1000 and charge the weaker
endpoint. Ignore the measure-zero ties.

At each ray we bound the probability it wins in at least one incident
base but some extra neighbour beats it in the weighted comparison.
The sum of the bounds must reach one. Write all allowances in units
of 10⁻⁷ and put

    A = 155524,   B = 26240,   D = 34160,   C = 438000.

By 011, a private ray with unweighted blockers costs at most

    P(m) = 2A + (m−2)B,

saving another A−B whenever m = 1. A centre without protection has
unweighted neighbours and costs at most U(m) from the simple circle
bound in 011, or [019](../four-bases/019-no-four.md) with two bases.
No three-blocker refinement is needed.

| m | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| U(m) | 0 | 310450 | 469875 | 562925 | 622096 |

The angular estimates below give three bounds.

1. A protected centre costs at most C.
2. One protected blocker at a private ray costs at most A+D.
3. One protected and one ordinary blocker in the same angular quarter
   between the two base mates of a private ray cost at most A+D+B
   together.

Consequently a private ray with j protected blockers costs at most
P(m)+jD, still saving A−B at m = 1. Indeed j > 0 implies k ≤ 4, so
m ≤ 3. For m ≤ 2 use the single bounds. For m = 3 necessarily j = 1.
If one ordinary blocker is in the protected blocker's quarter, use
bound 3 and one ordinary A. Otherwise the ordinary blockers are in
one quarter together, costing at most A+B by 011, and use bound 2.

## The finite count

For a sorted list of centre degrees m₁,…,m_w write n = 33−2w for
the private count and L = (4−(11−2w)) · number of fours for the
guaranteed deficient wings. An upper bound for total charge is

    Σ U(mᵢ) + 2nA + (2E−Σ mᵢ−2n)B − L(A−B)
        − h (U(3)−C−3D).

Each protected centre has three private neighbours, hence the 3D.
The expression increases with E. Maximising over the sorted lists in
{0,1,2,3,4} gives the following table.

| w | E at most | maximum | maximising list |
|---:|---:|---:|---|
| 4 | 32 | 9990600 | 3,3,3,3 |
| 5 | 33 | 9987704 | 3,3,3,3,3 |

Both are below 10⁷. At w = 4, E = 33, only 2,3,3,3 and 3,3,3,3
reach the threshold. In the first list, using all three protections
would give 9998715, so the two must be perpendicular to a three.

## An angular integral

Take the charged ray as the vertical axis. The strength t is uniform
on [0,1] and independent of azimuth u modulo π. Define

    H(r,s) = r |cos s| / √(1+r² cos² s).

A neighbour of horizontal angle b with weight ratio r to our ray
beats it exactly for t < H(r,u−b). Let M(u) be the smaller of the
two maxima of H(1,u−a) over the mate pairs of a centre, or the one
maximum for a private ray. Winning requires t ≥ M(u). Thus we need
the mean over u of

    max(0, max_b H(r_b,u−b) − M(u)).

For private rays put the mates at 0 and π/2. For centres set the
other two at α and α+π/2 with 0 ≤ α ≤ π/4 by symmetry.
For bound 1 all three r are 1000/1037. Bound 2 has one r = 1037/1000.
Bound 3 has that ratio and one r = 1, with both angles in [0,π/2].

## Why a grid suffices

Use angle mesh δ = π/N for the blockers and for α. The following
curvature estimates include all error terms used by the checker.

* For any of these ratios, H has second derivative ≥ −2 away from
  its zeros, where the derivative jumps upwards. In fact for
  y = r |cos s| the negative of its second derivative is
  y (1+3r²−2y²)/(1+y²)^(5/2). The factor y/(1+y²)^(5/2) is at most
  16/(25√5) < 1/3 and 1+3r² < 6.
* Round each blocker to either adjacent grid point with probabilities
  preserving its mean angle, allowing π as the copy of 0. Its
  expected H falls by at most δ²/4, by convexity after adding the
  square of the angle and variance ≤ δ²/4. The same loss suffices
  for the whole maximum. At each u keep the original maximising
  blocker in the comparison. Integrating shows some grid choice
  is within δ²/4 of the maximum, independently of blocker count.
* For centres also round α. The negative of a mate-pair maximum
  is convex between its downward corners at the two bisectors,
  by the same derivative formula. Each corner has slope drop
  4/(3√3) < 1. On a grid interval containing a corner the expected
  loss is at most δ/4. Indeed adding the positive part of the
  displacement from the corner makes this function convex, and
  the linear interpolation excess of the positive part is at most
  δ/4. Only two azimuth intervals of length δ encounter a corner.
  The mean loss is therefore at most δ²/(2π) ≤ δ²/6. As before,
  one can retain the original maximizing choice of mate pair.
* On the grid, sample the azimuth integrand at spacing δ/2. All
  mate-pair corners are sample points. On each sample interval the
  integrand plus u² is convex, being a maximum of convex functions.
  Trapezoidal integration of the integrand thus needs an upward
  correction of at most (δ/2)²/6 = δ²/24 in the mean, the trapezoid
  excess for u².

In all steps the origin of the azimuth circle is arbitrary. Signed
angle lifts on intervals avoid any wraparound issues.

## Reproduction and constants

Run `python3 -B check.py` here with assertions enabled. [check.py](check.py)
uses [enclosures.py](../enclosures.py) to round H outwards to units of
10⁻¹¹. The tables use integers only. Each sampled average is rounded
up, and the total continuous correction uses π² < 10.

| bound | N | sampled upper bound | add at most | allowance |
|---|---:|---:|---:|---:|
| 1, centre | 224 | 436946 | 914 | 438000 |
| 2, one blocker | 640 | 189594 | 72 | 189684 |
| 3, two in one quarter | 80 | 206614 | 4558 | 215924 |

For a centre with equal blocker ratios, in the gap between consecutive
blockers the nearer endpoint supplies the maximum. Sum the first half
of that gap at one endpoint and the second half at the next, using
prefix sums. The midpoint is a sample point. Endpoints of half-open
intervals count just once, giving the periodic trapezoidal sum. Three
distinct grid blockers suffice, since coincidences can only gain by
adding blockers. Hence the centre calculation needs only the triples
of grid indices and the 57 possible α values.
