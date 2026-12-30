# Eleven bases in disjoint bow-ties and loose bases need 32 extra edges

**Partial result toward twelve bases.** Suppose a real KS set has eleven
bases, each sharing at most one ray with other bases, with each ray in at
most two bases. Then it has at least **32** orthogonal pairs outside the
bases. This includes the case of 29 rays in four bow-ties and three loose
bases, improving the 31 in [round 37](../../notebook/37-squeezing.md).
It does not exclude eleven bases, even in this case. I only count the
rays in bases, since one can ignore the others.

The argument builds on the winner selection and shared-ray event in
[Kirchweger, Peitl and Szeider](https://doi.org/10.5281/zenodo.25687697),
archive files `Ang/Select.lean` and `Ang/Stmt12.lean`. The new step here
is an upper bound **0.05556** when the shared ray has three extra edges,
where the bound from their formula is 0.05629248. It comes from matching
gaps on the circle, allowing a proof using six tangents. This is a draft
hand proof. Directed arithmetic for the constants is in [check.py](check.py).

## Selection and accounting

Choose a random unit vector p. Its strength at a ray v with unit
representative is |p·v|. Ties have zero measure. Call a ray a winner if
strongest in some incident base. Select all shared winners, then select
the private winners from bases without a selected ray. Each base is met
once. Since the set is KS, some selected pair is orthogonal outside the
bases. Its weaker endpoint is a winner beaten by an extra neighbour.
Consequently the shares of these events summed **over rays** are at
least one, counting a shared ray's event just once.

Use angles in units of π/2 and the function

    G(u) = (4/π) asin(sin(πu/4)/√2).
    G'(u) = cos(πu/4) / √(1+cos²(πu/4)).

For a private ray with m extra neighbours, the event has probability at most

    0.0155524 min(m,2) + 0.002624 max(0,m−2).

Indeed this probability is 1/3 minus the polygon share in
[note 001](../pentagon-loss/001-pentagon-loss.md). Between its two mates
each of the two arcs of length 1 contributes at most k G(1/k)/2 to
the sum subtracted in the polygon formula if divided into k gaps.
The baseline k=1 in both arcs gives probability zero. The first and
second increments per arc are at most the two displayed constants,
and concavity of k G(1/k) gives the rest.

For a shared ray, rule 1' from [round 22](../../notebook/22-colouring-rules.md)
gives m ≤ 4, since five bases are untouched and two contain the ray.
Each extra neighbour touches at least one further distinct base.
The upper bounds below are in units of 10⁻⁷.

| m | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| shared event | 0 | 310450 | 469875 | 555600 | 622096 |

With w bow-ties there are 33−2w private rays. If there are at most 31
extra edges the sum of private extra degrees is at most 62−Σ m, where
the sum runs over the w shared rays. Applying the private increments
in decreasing order and maximising over all multisets of w entries
from 0 to 4 gives the following upper bounds. The checker enumerates
these small multisets without needing to enumerate graphs.

| w | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| total × 10⁷ | 9642488 | 9801315 | 9960142 | 9979371 | 9998600 | 9998600 |

All are below 10⁷. It remains to justify the shared table.

## The circle seen from the common ray

Take the shared ray as the vertical axis. The azimuth of p modulo π is
uniform on a circle of circumference 2 in our units. The absolute vertical
component is uniform on [0,1] and independent. Parametrise it by G'(u).
Only 0 ≤ u ≤ 1 matters. Above G'(0) no horizontal neighbour can beat
the vertical ray. Below G'(1) the vertical ray cannot win a base.

At this height a horizontal ray beats the vertical ray exactly within
azimuthal distance u/2 from its direction. Thus the region A where
the vertical ray wins at least one base is the union of four arcs
of length 1−u centred at the two bisectors from each base.
The arcs occur in opposite pairs separated by 1. The region B where
some extra neighbour beats it is the union of m arcs of length u.
With | | denoting length, the probability of interest is

    (1/2) ∫₀¹ |A ∩ B| (−G''(u)) du.

The simple bound min(4−4u,mu) on the length integrates by parts to

    ((4+m)G(4/(4+m)) − 4G(1))/2.

This proves the entries for m = 1,2,4.

## Three extra neighbours

Write e for the successive centre spacings of B, summing to 2. First,
if some e ≥ 1, the uncovered part of B includes an interval of length
1−u. In a unit interval A occupies |A|/2 by periodicity. The unit
interval containing that uncovered interval therefore contributes at
most u to the intersection. Its complement contributes at most
2(1−u). Thus the length is at most min(3u,2−u,4−4u). This integrates to
(4G(1/2)+3G(2/3)−4G(1))/2 < 0.05556.

Now all e < 1. The successive centre spacings of A alternate between
d and 1−d. Write a for **one minus** a spacing, so the four values
also alternate between d and 1−d. Gaps in A have length (u−a)₊
and centre at the midpoint of the corresponding spacing. Gap centres
in A are exactly 1/2 apart. Likewise gaps in B have length (e−u)₊.
For each u,

    |A ∩ B| = 2 − Σ (u−a)₊ − Σ (e−u)₊ + |Aᶜ ∩ Bᶜ|.

Ignoring the last term the integral, with its factor 1/2, gives

    (1/2) Σ G(e) + G(d) + G(1−d) − 2G(1).

Take one gap of each kind with centres at circular distance r. They
intersect with positive length at some height exactly when 2r < e−a.
This involves no choice of direction on the circle since e < 1.
Their intersection length as u varies is

    max(0, min(u−a, e−u, (e−a)/2 − r)).

The intersecting pairs give a cyclically ordered **partial matching**.
Indeed r < (e−a)/2 is strictly less than both e/2 and (1−a)/2.
Each centre is inside the other's original spacing interval. These
intervals are disjoint within each family, apart from endpoints.

Integrating the trapezoid by parts, a matched B gap replaces its
G(e) in the sum by

    G((e+a)/2+r) + G((e+a)/2−r) − G(a).

Consider two successive matched A gap centres in cyclic order, values
a and b and separation D in this order. With only one match take D=2.
Suppose l unmatched B gaps lie between their partners. The right
argument from the first split, the l intervening spacings and the
left argument from the second split sum to D+(a+b)/2. Indeed the
split arguments, ordered spatially, are the distances from the A gap
centre to the left and right ends of its partner spacing, each increased
by a/2. Their G terms sum to at most

    (2+l) G((D+(a+b)/2)/(2+l))

by concavity. Apply this round the circle and keep the −G(a) terms.

## Six concave bounds

The following table gives bounds on the probability **plus 2G(1)**.
Exchange d and 1−d as needed. For one match use d for its value a.
For two opposite matches or three matches use d for the repeated value.
For adjacent matches there is a single unmatched B gap whose position
gives the two cases. Without matches use Jensen on the three spacings.

| matches | bound before subtracting 2G(1) | tangent at d |
|---|---|---:|
| none | 1.5G(2/3)+G(d)+G(1−d) | 1/2 |
| one | 2G((2+d)/4)+0.5G(d)+G(1−d) | 4573/10000 |
| two opposite | G((1+d)/2)+1.5G((1+d)/3)+G(1−d) | 4017/10000 |
| two adjacent | G(1/2)+1.5G(2/3)+0.5G(d)+0.5G(1−d) | 1/2 |
| two adjacent | 1.5G(1/3)+G(1)+0.5G(d)+0.5G(1−d) | 1/2 |
| three | 2G(1/2)+G((1+d)/2)+0.5G(1−d) | 1/3 |

Each row is concave in d on [0,1]. Its tangent at the indicated rational
point bounds the entire row from above. After subtracting 2G(1), the
larger endpoint of each tangent is below 0.05556, the largest below
0.055556. Run `python3 check.py` here to check those constants.

The ten-base forcing examples from [round 38](../../notebook/38-all-angles-at-once.md)
do not themselves exclude eleven bases. They prescribe a particular
ray's value. This proof instead exploits uncolourability before choosing
a ray. The outstanding cases include graphs with 32 or more extra edges
and bases sharing two or more rays with the rest of the system.
