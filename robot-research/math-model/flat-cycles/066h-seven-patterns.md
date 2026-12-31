# Higher contact counts on seven twelve-base patterns

Suppose 29 distinct real rays in dimension three are covered
by exactly twelve geometric bases. Impose every perpendicular
pair and basis. Write E for the number of perpendicular pairs
outside the bases.

**Theorem, computer-assisted.** Uncolourability requires the
following counts, using [flat12](../flat-data/flat12.txt) line
numbers.

| Lines | E at least | Total perpendicular pairs at least |
|:---|---:|---:|
| 33, 41, 44, 51 | **28** | **64** |
| 45, 52, 53 | **29** | **65** |

This uses averaging on the sphere and small degree tables.
There is no search over which rays form the E pairs. On line 52
it helps to give one shared ray a 5% advantage over **another
shared ray** in their comparison.

## 1. Degree tables

Use [066f](066f-three-interior-edges.md) for ray criticality
and flatness. A centre belongs to two bases, a private ray to
one. Each centre has a code consisting of the numbers of other
centres in its bases in decreasing order. Let z denote the
number of centre mates of a ray. At a centre this is the
sum of the digits. Write m for extra degree and q for the
number of extra neighbours that are centres. Then k = z+m+q
is at most four at centres, five at private rays by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).

Take E one below the required bound, since the smaller values
are already excluded by
[056r](../base-types/056r-blocked-candidates.md).
Use [066e §1](066e-ordinary-comparison.md) for the lower bounds
on m. At private rays and centres of code 10 require m ≥ 1 and
at code 00 require m ≥ 2. At code 20 require m ≥ 1 as well.
Such a centre occurs here only on lines 51 and 52. On line 51
E = 27 suffices for the argument of 066e. On 52 the three
centres of code 20 form a basis, with the other four of code
00. If one of the three had m = 0, the basis would be
redundant. After omitting it the centre graph has no edges.
Thus [066d](066d-redundant-basis.md) gives E ≥ 33.

Sort m within each code and put

    M = Σ_centres m,      d = 2E−M,
    H = Σ_private (m−2)₊,      D = 44−d+H.

Here D counts private rays with m = 1. As in 066e enumerate
the centre lists and max(0,d−44) ≤ H ≤ d−22. Keep both (1)
and (2) of 056r with savings minimised separately using D.
There are 46 surviving rows and **H ≤ 1** throughout.

| Line | E tested | Codes | Rows | Of which H = 1 | Minimum deficit |
|---:|---:|:---|---:|---:|---:|
| 33 | 27 | 00 00 00 10 10 11 11 | 3 | 0 | 63090 |
| 41 | 27 | 10 10 10 10 10 10 11 | 11 | 1 | 6140 |
| 44 | 27 | 00 00 10 10 10 10 11 | 1 | 0 | 134130 |
| 45 | 28 | 00 00 00 00 10 10 11 | 11 | 1 | 13390 |
| 51 | 27 | 00 00 10 10 20 20 20 | 6 | 0 | 25290 |
| 52 | 28 | 00 00 00 00 20 20 20 | 10 | 2 | 850 |
| 53 | 28 | 00 00 00 10 10 10 10 | 4 | 0 | 46990 |

## 2. Angular prices

Use the necessary inequality of [066c §2](066c-two-paths.md),

    10⁷ ≤ 15850 U + 94500 + Σ T(v),

with the choices and transfers of 066e, no marks or reserves.
Here U counts disjoint basis pairs with no contact. On a
centre to private comparison use ordinary strengths for k = 4
at the centre or code 20. Otherwise multiply the centre
strength by 1.05. Call these two labels a and b at the private
end. The local upper prices T for centres are as follows in
increasing q starting at zero, before the special comparison
of §3.

| Code | m | Prices |
|---:|---:|---|
| 00 | 2 | **434000, 446000, 461000** |
| 00 | 3 | 542820, 575300 |
| 00 | 4 | 627600 |
| 10 | 1 | 374400, 388500 |
| 10 | 2 | 531350, 562400 |
| 10 | 3 | 596000 |
| 11 | 0 | 307000 |
| 11 | 1 | 517900, 538500 |
| 11 | 2 | 589900 |
| 20 | 1 | 461900, 470000 |
| 20 | 2 | 601480 |

The bold row is new. All other entries use 066e,
[040d §2](../turn-count/040d-multiple-centre-mates.md)
and [042c §3](../three-bowties/042c-marked-comparisons.md).
For private m = 1,2 use 152100 and 289060 as in 066e,
temporarily crediting the 3100 deduction on an a comparison
even when m = 1. Restore 3100 D in the private sum.

For m = 3 we have q ≤ 2. Replace any a blocker by an ordinary
private one for this local estimate. This preserves the
comparison ratio, penalties and turn reward. It costs at most
7875 for one more harmonic term, 2625 for the correction
in 040d and 3100 for the transfer, in total 13600 per a.
The remaining estimate uses just b and private blockers, so
[040c (3)](../turn-count/040c-tangent-turns.md) gives 339700.
Thus an upper bound on the private sum is

    22·289060 + (50640+2·13600) H − (136960−3100) D.

## 3. Comparisons among centres

At each centre take all q with q ≤ m and k ≤ 4. Require the
sum even and at least twice every q. Moreover every extra
pair between centres of nonzero code must join two centres
of code 10 with m = 1 by
[066g](066g-high-ordinary-pair.md). Therefore the sum of q
over nonzero codes excluding those particular centres is
at most the sum over code 00.

On line 52 write h for the sum of q at the three centres
of code 20, and a for the sum at the other four. By
[056av](../base-types/056av-ordinary-interiors.md), at
least three of those four are nonorthogonal to all three
in the basis. Thus h ≤ 1. The graph of extra pairs among
the four has no triangle or square, so is a forest.
It has at most three edges and a ≤ 6+h. At a = 6 parity
forces h = 0. No q among the four can then be zero.

At **a = 7** the four have q values 2,2,2,1. Deleting the
one edge to the basis leaves a tree on four vertices. So
the endpoint of that edge on the code 00 side has q = 2
and hence m = 2. Its other end has code 20 and m = q = 1.

On this one edge multiply the strength of the code 00 end
by 1.05. Separate weights on individual comparisons are
allowed by [042c §1](../three-bowties/042c-marked-comparisons.md).
On both ends the only term changing before the estimates
is the probability of winning a basis and losing some
comparison. There are no transfers on this edge. The new
upper prices are 401500 and 515500 respectively. This saves

    461000 + 470000 − 401500 − 515500 = 14000.

## 4. Summing and verification

For each retained choice let s = Σ_centres z/2 and take

    U = 66 − 7 − s − E − M − Σ_centres q/2.

This is the count in 066c §3, using the seven sharing pairs,
the s contacts via adjacent centres and the contacts supplied
by each extra pair. The deficit in §1 is 10⁷ minus the largest
upper bound in §2, including §3. Every deficit is positive.

Run `python3 -B seven_patterns.py` here after checking the
cited estimates. The [script](seven_patterns.py) checks the
tables and the five new prices with
[check_many.cpp](../turn-count/check_many.cpp). For code 00
with m = 2 the ordinary caps before adding 43400 per b are
347200, 402600, 461000. The two special tests place the
opposite centre first among the extra blockers. At the code
00 end use blocker ratio 1/1.05 on that edge and one on the
other edge, without sorting the two angles. At the code 20
end use ratio 1.05. All ratios and harmonic corrections are
within the rounding bounds of 040d §4. The tests visit
14662, 27797, 12070, 28789 and 911 boxes respectively.
