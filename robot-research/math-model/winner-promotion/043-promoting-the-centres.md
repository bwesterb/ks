# Changing who wins at the shared rays

**Theorem.** Suppose four disjoint bow-ties and three loose bases
are the full list of bases on 29 real rays in dimension three. If
uncolourable, the system needs **at least 35 orthogonal pairs outside
the bases**. The proof uses angular estimates and counts, without
listing any graphs.

This is [flat line 7](../flat-data/flat11.txt#L7). It is already
excluded by [026g](../flat-winners/026g-no-four-bowties.md), which
completed a search at 34 and 35 pairs. The point here is a direct
argument at 34 and a method that can also be used for other profiles.
The present bound leaves 35 open on the lower-bound side. It gives
no new universal minimum ray count.

The change from [026](../flat-winners/026-weighted-conflicts.md) is
to give a shared ray an advantage **when deciding who wins a base**,
in addition to an independently chosen advantage when charging the
loser of a conflict. The worst upper bound at 34 pairs before using
wing angles was 1.009556 in [026e](../flat-winners/026e-centres.md).
Here the corresponding bound is 1.0005092. Accounting for the angles
brings this below one, with a certified upper bound of **0.99991880**.

## 1. Two comparisons

A bow-tie consists of two bases meeting at their centre C, with
four remaining rays called wings W. The three loose bases have
nine rays L in total. Both wings and loose rays are private, meaning
that each belongs to one base. Extra pairs are orthogonal pairs in
no base. Let E count them. Write m for a ray's extra degree, q for
its number of extra neighbours that are centres and

    k = m + q + [wing].

We will use k ≤ 4 at each centre and k(x)+k(y) ≤ 7 on every extra
pair, as in [026](../flat-winners/026-weighted-conflicts.md).

It suffices by [026d](../flat-winners/026d-no-33.md) to exclude
E = 34. At this value [026e](../flat-winners/026e-centres.md)
leaves centre degrees 3333 or 2333, with every private m ≥ 2. These
are angular and counting results. No result from graph completion is
needed. Let t be the number of degree-two centres and j the number
of CC extra pairs. Only (t,j) = (0,0), (1,0), (1,1) are possible.
Two centres of degree three cannot be adjacent since both would have
k ≥ 4. A centre of degree two adjacent to one of degree three must
have k ≤ 3 and so has no other centre neighbour.

For a uniform unit direction p, put the strength of a unit ray v
equal to |p·v|. Ignore the null set of ties. Use two rational numbers

    r = 189/200 = 0.945,           λ = 219/200 = 1.095.

* Multiply the strength of every centre by 1/r to determine the
  winner of each base. Select every centre winning at least once.
  In the remaining uncovered bases select the winning private ray.
* For every extra pair of selected rays, compare the original
  strengths with centres multiplied by λ. Charge the weaker ray
  in this comparison.

Each base is hit exactly once. In particular a promoted centre
covers its whole bow-tie even if it won only one base. Any uncolourable
system therefore has a charged ray. For each v, use the probability
that v wins at least once and is beaten by at least one of its extra
neighbours in the second comparison. This can only overcount, so

    sum of these probabilities ≥ 1.                               (1)

These weights are specific to this profile. In a family with
adjacent shared rays one would also have to charge conflicts between
selected shared rays in the same base.

## 2. Angular allowances

All probability allowances from here on use units of 10⁻⁸. Write

    A = 1555240,     B = 262400,     L = 2462420,
    W = 1312090,     P = 1507310,    S = 2155910.

Here W in a formula for a cost denotes the displayed number. The
letters in labels such as WW and CW still denote types of rays.

A loose ray costs at most

    2A + (m−2) B + q (L−A).

A wing costs at most

    2W + (m−2) (P−W) + q (S−W).

The centre allowances are as follows.

| m | q | Cost |
|---:|---:|---:|
|2|0|3972300|
|2|1|5096000|
|3|0|4497330|
|3|1|5682100|

To justify the private formulas, note that when k ≥ 5 every extra
neighbour has k ≤ 2. This allows at most one centre. All remaining
neighbours must be in loose bases since a wing has k ≥ 3. Each
loose base can supply at most one such neighbour and a loose ray
cannot use its own base. Hence m ≤ 3 at a wing, m ≤ 4 at a loose
ray, and m = 4 requires q = 0. A wing with m = 2 or 3 and a loose
ray with m = 3 have q ≤ 1. In case 3333 a wing of degree three
necessarily has q = 0.

For a private ray, use its two mates to divide the projective
azimuth circle into two quarters of length π/2. For an ordinary
private blocker the event being charged lies entirely in its own
quarter, since both mates have selection weight at least one.
A blocker in the opposite quarter cannot beat both mates. A centre
blocker can cross a quarter boundary.

* With only ordinary blockers at a loose ray use the ordinary
  allowances of [011](../twelve-bases/011-bowtie-bound.md), with
  first cost A and subsequent cost B in each occupied quarter.
  In particular two ordinary blockers in one quarter cost ≤ A+B.
* Charge individual blockers at m = 2, using A or L at a loose
  ray and W or S at a wing, the second allowance of either pair
  for a centre blocker. At a wing, two ordinary blockers in one
  quarter cost ≤ P. This also handles three ordinary blockers by
  grouping two in the same quarter and leaving one single.
* At m = 3 and q = 1 use a pair of ordinary blockers in one quarter
  and a single centre whenever possible. If the ordinary blockers
  are in opposite quarters the full three-blocker estimate below
  fits the same budget.

There is a further saving at a **single** blocker v of a wing
with centre u. For a fixed placement let a = (u·v)². Decrease
the single allowance by

    2000000 (a−0.438)²  for an ordinary blocker,
    2000000 (a−0.413)²  for a centre blocker.                      (2)

The displaced target values matter. Promotion changes the
angle at which a blocker costs the most.

## 3. Summing the allowances

Let p now count wings of extra degree three, a the number of LL
pairs and b the number of CL pairs. There are d = 12−t−2j−b CW
pairs. The total private degree is 68−(12−t) = 56+t, so the loose
rays have excess 6+t−p above degree two. In particular p ≤ 6+t.
The number of WL pairs is

    24 + t − p − 2a − b.

Every CL pair uses both contacts of that loose base with the two
bases of the bow-tie. Each disjoint pair of bases allows at most
one contact, since two would give either a coincidence or a square.
Thus WL + 2b ≤ 24, giving

    b ≤ p + 2a − t,               0 ≤ a ≤ 3.

Before subtracting (2), add the four centre allowances to

    18A + 32W + (6+t−p) B + p(P−W) + b(L−A) + d(S−W).            (3)

For 2333 the largest totals are 98,881,110 for j = 0 and
99,501,940 for j = 1, each contradicting (1).

## 4. Pairs of bow-ties in 3333

Now t = j = 0. There are 12−b arrows CW and p+a+b−2 extra pairs
WW, the latter by subtracting CC, CL, CW, LL, WL from 34. Every
arrow ends at a wing of degree two, so all arrow savings in (2)
are available. Among WW, at most 2p ends miss the saving since
only the paired blockers at a degree-three wing need be omitted.
No WW misses it at both ends because both k values would be at
least four.

As in [026b](../flat-winners/026b-no-38.md), between two bow-ties
there can be at most one arrow and at most three pairs from WW
and CW combined. Use the same two-variable projection calculation
as [026d](../flat-winners/026d-no-33.md), now with the two displaced
targets of (2). Here are lower bounds on the sum of the retained
squares, in millionths. A blank can be replaced by zero.

| Arrows | WW | No omitted WW ends | One omitted | Two omitted |
|---:|---:|---:|---:|---:|
|1|1|5500|||
|1|2|32400|10100||
|0|3|95000|42000|13000|

For completeness let x,y be the two centres, c = (x·y)². In an
arrow, c is the argument a of (2). For WW between wings u,v of
x,y, use s = (u·y)² and z = (v·x)². The corresponding arguments
are s,z and c = (1−s)(1−z) by resolving x,y along u,v and their
common normal.

* With one arrow and one WW this gives the three arguments directly.
* With one arrow and two WW, take s,z to be the squared projections
  onto the source centre of the two target wings involved in WW.
  Those wings are mates since the other target base is occupied by
  the arrow. Thus c = 1−s−z, with WW arguments
  (s,z/(1−s)) and (z,s/(1−z)).
* With three WW take the one in both the repeated row and repeated
  column of the two-by-two array of bases. Write its arguments
  as s,z. The other two contacts each use a mate on one side,
  since an outside ray meets at most one wing of a given bow-tie.
  Put e = (1−s)z and f = (1−z)s. These are 1−c−s and 1−c−z.
  The three pairs are (s,z), (e,s/(1−e)) and (f,z/(1−f)).

The checker quarters the unit square in s,z with integer interval
bounds at scale 2²⁸, keeping quotients in [0,1] and allowing every
pattern of omitted ends. The largest subdivision depth is eleven.

For each of the six pairs of bow-ties add a row of this table or
a zero entry. Retain the least sum at each triple of counts of
arrows, WW and omissions. For fixed p,a,b take the entry with
12−b arrows, p+a+b−2 WW and at most 2p omissions. Each unit saved
in the table subtracts **two** from (3) plus the centres, since
2,000,000 times a millionth is two. Maximizing over a,b gives

| p | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Total |99931120|99973700|99991880|99978860|99917240|99864700|99808880|

Each entry is below 10⁸, contradicting (1).

## 5. Verifying the angular constants

Run the two checks from this directory. The programs use only
integers, standard Python and a C++17 compiler supporting __int128.

    g++ -O3 -std=c++17 angular.cpp -o /tmp/check043
    /tmp/check043
    python3 -B projection.py

The second check covers the projection table and totals. Here are
the details behind [angular.cpp](angular.cpp), adapting the sampling
proof in [026](../flat-winners/026-weighted-conflicts.md).

With the charged ray vertical its absolute strength is uniform on
[0,1], independently of projective azimuth v uniform modulo π.
Write

    H(d,u) = d |cos u| / √(1+d² cos² u).

A transverse ray at angle β with weight ratio d beats the vertical
one when its strength is above the vertical strength after weighting.
Equivalently the vertical strength lies below H(d,v−β).
The integrand is the positive part of the maximum blocker threshold
minus the winning threshold. Blockers have ratios 1 or λ against
private rays, and 1/λ or 1 against centres. For a loose ray the
winning threshold is max(H(1,v),H(1,v−π/2)). For a wing, take the
centre at angle zero and replace the first ratio by 1/r. For a
centre use the smaller of the two mate-pair thresholds, with both
ratios r and relative rotation α in [0,π/4].

Use mesh δ = π/N for the blocker angles and α, with azimuth samples
at spacing δ/2. The following table includes all corrections. The
two rows labelled opposite check the m = 3, q = 1 case with the two
ordinary blockers in different quarters.

| Case | N | Sampled upper + correction |
|---|---:|---:|
| W single with ordinary penalty |2048|1312023 + 60|
| W single with centre penalty |2048|2155845 + 60|
| L single with centre blocker |2048|2462357 + 60|
| W ordinary pair in one quarter |1024|1507062 + 239|
| W opposite |512|3517408 + 954|
| L opposite |512|4100732 + 954|
| C two private blockers |128|3951909 + 20346|
| C one private and one centre |128|5075566 + 20346|
| C two private and one centre |128|5661749 + 20346|
| C three private blockers |512|4496057 + 1272|

**Rounding the marks.** Between upward corners, H has second
derivative at least −4/3. Indeed its negative second derivative
with z = d |cos u| is

    z (1+3d²−2z²)/(1+z²)^(5/2)
      ≤ (1+3λ²) · 16/(25√5) < 4/3.

Round each angle to either adjacent grid point preserving the mean.
The variance is at most δ²/4, so adding a quadratic to obtain
convexity bounds the expected loss by δ²/6. The same bound works
for a maximum by keeping its original maximizing branch. For the
single penalties, in probability units, the added function
0.02 (cos² β−b)² has second derivative at least −0.08, costing
at most δ²/100 more. Quarter boundaries are grid points.

**Centre rotation.** The negative of a mate-pair threshold is convex
between its two downward corners. For equal ratios their slope
drops are at most one, since 2z/(1+z²)^(3/2) < 1. As in 026,
a downward corner is covered by subtracting a multiple of the
positive part of the displacement from it. Integrating the linear
interpolation excess of this ramp over corner location gives half
the rounding variance, by integrating the triangle on the rounding
interval. Each of the two corners sweeps the rounding interval
once as azimuth varies. Thus rounding α costs at most δ²/(4π) in
the mean. In taking maxima we can again keep the original branch.

**Azimuth.** For centres, all downward corners of both negative
mate-pair thresholds now fall on azimuth samples. The same is true
at a loose ray. Elsewhere the integrand has second derivative
bounded below by −4/3 in the sense that it becomes convex on each
sample interval upon adding (2/3)v². Trapezoidal sampling at spacing
δ/2 thus costs at most δ²/36 in the mean, by integrating the added
quadratic. At a wing, the unequal mate weights move the two
downward corners off the grid. Their slope drops are at most
(1+1/r)/(1+1/2)^(3/2) < 6/5 since each crossover has z ≥ 1/√2.
At each corner allow an additional ramp interpolation error of
(6/5)(δ/2)²/8 in the integral. The two together cost at most
δ²/40 after dividing by π.

All corrections together are below δ²/4 at private rays and
δ²/3 at centres. The code uses π² < 10 and rounds costs upwards.

**Computing the samples.** All grids use powers of two. Half-angle
formulas with integer square-root comparisons enclose the cosines
at scale 10⁸. To evaluate H at a scaled cosine, compare squares
after clearing denominators. Each product fits the signed integer
width used in the code.

For private singles, reflect into the first quarter. For an
ordinary pair in one quarter try all placements there. For
opposite quarters fix the centre blocker, reflected into the
first quarter. The two ordinary angles then maximize the quarter
sums independently since neither can earn any charge outside its
own quarter.

At a centre with two blockers, simply sum their separate maxima
at fixed α. For three homogeneous blockers, use the nearest on
each side of every midpoint within the cyclic gaps between them.
These midpoints are azimuth samples. Prefix sums give each gap
cost, so the maximization needs just three cyclic gaps per triple
of grid angles. Duplicate blockers never improve on adding a new
blocker. With a single exceptional blocker, fix its angle first,
add its charge and raise the winning threshold to at least its
blocking threshold before using two cyclic gaps for the ordinary
blockers. The mate envelope has period π/2, so the exceptional
blocker can be restricted to a half-circle of projective azimuth.
