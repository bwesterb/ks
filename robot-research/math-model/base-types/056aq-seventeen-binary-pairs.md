# The exact one-full-triple obstruction uses seventeen pairs

**Theorem.** Prescribe a real ray x at one in dimension three.
Require at most one selection on each perpendicular pair and
exactly one in each listed orthogonal triple. A triple is full
if all three of its rays are distinct from x and nonorthogonal
to x. A binary context is a triple missing x with a horizontal
ray, meaning a ray perpendicular to x.

With **one full triple**, the fewest binary contexts that can
forbid x at one is exactly **seventeen**. The lower bound uses
a small integer check. The matching construction is by hand.

Thus prescribing x always works with at most seventeen listed
triples and at most one full triple, while eighteen can fail.
The construction concerns a prescribed value in a list of
triples. It does not assert a KS obstruction without the
prescription.

The same threshold was obtained independently and already checked
in [Lean](../../lean-structure/AngularRecords/Main.lean). Its
[example](../../lean-structure/AngularRecords/Examples.lean) uses
quadratic equations for the intermediate slopes. The construction
below uses reflection symmetry and equal turns on six of its
subpaths.

## 1. Sharpening angular records

Use the proof and notation of
[056ak](056ak-fifteen-binary-pairs.md), now with B = 16.
Briefly, represent an active ray by its planar slope a, so
the ray has direction (a,1) and x is vertical. The three
slopes of the full triple are roots. A binary pair offers T
and −T/|T|² with |T| ≥ 1. Selecting a source slope forces T
if T is the orthogonal projection of the source onto its
own planar line. For each root the options forced along these
arrows must yield a perpendicular pair. The two paths to
this pair give m angular records at the root.

The first change to 056ak is the numerical bound excluding
an extra revolution in §3 there. The checked height caps are
less than M = .428, so

    R² ≤ 1 + 1/(1−2M) < 2.82²,       log R < 1.04.

The latter follows by summing the exponential series through
degree five. Opposite-sign records at the same long option
satisfy (dₐ+d_b)² ≤ 64 log R < 66.56 by the same Cauchy
bound with at most 32 increments. An extra revolution would
require at least 2π+β ≥ 5π/2+1/R > 8.20, impossible. Each
opposite-sign pattern still contributes at most one.

The second change tightens both bounds in (3) of 056ak.
For record j on one arm let d be its absolute lifted angle,
k = m+1−j, and l the root's lower height. For d ≤ π we need

    cos(d/j)^j cos((π−d)/k)^k ≥ l/(1−l),                         (1)

with both average angles below π/2. Indeed the first j
increments on that arm sum to d. The remaining k angles of
056ak (1) sum to at least π−d. Apply concavity of log cos
to both groups separately.

The left side increases up to d = jπ/(m+1) and decreases
thereafter on its domain. The derivative of its logarithm is
tan((π−d)/k)−tan(d/j). Thus an infeasible test point below
the maximum raises the lower bound. If d is already bounded
below π, an infeasible test point above the maximum lowers
the upper bound. Whenever either arm length j > 0 gives
inconsistent endpoint bounds, reject that split of m into
positive and negative records.

The [checker](angular_records.cpp) keeps the 056ak computation
as its default. For the new bound run

    g++ -std=c++20 -O3 -DSIXTEEN angular_records.cpp -o /tmp/ks-records16
    /tmp/ks-records16

Use 3141592 < 10⁶π < 3141593. In the bisection for (1) the
integer centre is the floor of 3141592j/(m+1). Only integers
strictly below this centre or at least two above it are tested.
For an upper bound on the product, round both average angles
down, and both cosines and powers up as in 056ak. All other
tests remain the same. The run excludes every split in
**77,989 height boxes**, maximum depth **15**.

## 2. A symmetric construction

In the slope plane write (r,φ) in polar coordinates. Set

    A = √(17/8),       B = √(33/17),
    β = arccos(−1/(AB)),        γ = π−β.

Use the full triple with slopes (A,0), (B,β), (B,−β).
Indeed the first slope has dot product −1 with both others,
and B² cos(2β) = 2/A²−B² = −1.

A **step** of signed size t from slope (r,φ) puts in the
binary pair with long slope T = (r cos t,φ+t) and short
slope −T/|T|². Here |t| < π/2 and each resulting radius
will exceed one. Complete each pair by its horizontal normal.
The source has dot product −1 with the short slope, so the
step is forced when x and the source are selected.

Pick a ∈ (.983,.984) with

    R = A cos²(a/2) = B cos³((β−a)/3).

Also set U = B cos³(γ/3). Choose d ∈ (0,.39), e ∈ (0,.48)
solving

    −R² cos² d cos(2a+2d) = 1,
    R U cos e cos(a−e) = 1.

The following paths share three long options. Start each
path at the indicated root and take steps of the given sizes.

| Root angle | First path | Second path |
|---|---|---|
| 0 | a/2, a/2, d | −a/2, −a/2, −d |
| β | three times (a−β)/3 | three times γ/3, then e |
| −β | three times (β−a)/3 | three times −γ/3, then −e |

The three shared polar points are (R,a), (R,−a), (U,π).
There are at most 6+7+7−3 = **17** binary contexts.

For the first root the two final slopes have radius R cos d
and angular separation 2a+2d. Their perpendicularity in space
is the first equation. For the second root the endpoints are
(R,a) and (U cos e,π+e), giving the second equation. Reflection
handles the third root. Thus each choice on the full triple
forces two perpendicular selections. Since x cannot be one,
§1 also shows that the seventeen contexts are distinct.

## 3. Existence of the parameters

Here are rational checks for the three applications of the
intermediate value theorem. All decimals in the inequalities
denote rationals. For example, each cosine below can be bounded
on [0,2.8] by the Taylor sums of degrees fourteen and sixteen,
with square roots enclosed by squaring decimal endpoints to
six places.

First 2.0855 < β < 2.0857 by comparison with −√(8/33), and
1.0558 < γ < 1.0561. Put

    F(a,b) = A cos²(a/2) − B cos³((b−a)/3).

This increases in b on the relevant rectangle. We have

    F(.983,2.0855) > .0006,       F(.984,2.0857) < −.0002.

Hence a exists. The bounds on a and γ give

    1.132 < R < 1.134,       1.152 < U < 1.153.

At d = e = 0 the left sides in §2 are bounded above by

    −1.134² cos(1.968) < .50,       1.134·1.153 cos(.983) < .73.

At d = .39 and e = .48 they are bounded below by

    −1.132² cos²(.39) cos(2.746) > 1.01,
    1.132·1.152 cos(.48) cos(.504) > 1.01.

Thus both equations have solutions. Even 1.132 cos(.39) and
1.152 cos(.48) exceed one, so all final and intermediate
radii meet the claimed condition. This completes the example.
