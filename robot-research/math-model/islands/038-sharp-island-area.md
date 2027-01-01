# How much of the sphere can one island occupy?

**For eleven bases at least 33 islands are necessary. If exactly 33
occur, each occupies a different sector of its failed base.** More
generally at least 23 distinct sectors must occur, however many
islands there are. These are necessary conditions. They do not settle
whether eleven bases suffice.

This sharpens the 31 in [round 33](../../notebook/33-the-pattern-rule.md#3-one-mistake).
It also solves the equal-count cases of the local area problem called
f in the earlier work on islands. The single-island constant is

    F(1) = 1/4 − 3 asin(1/3)/(π√2) = 0.02052946418…

The maximum is sharp **even for an actual island of a ray-critical
KS system**, by [099a](../local-forcing/099a-a-largest-island.md).
The construction there uses many rays.

## Setup

Take T required orthonormal bases of distinct real rays in dimension
three, with no colouring. We may discard all rays outside the bases
since such rays can always get zero. Allow all pair orthogonalities.

Take a random direction p and select all rays with |p·v| > 1/√2,
using unit representatives. The selected rays are independent. Ignore
the finitely many boundary circles of measure zero. A base fails if
none of its rays is selected. Each base fails with probability

    g = 3/√2 − 2.

There is at least one failure everywhere. An island is a connected
open cell of constant selection with just one failure. If M is the
number of failures, then 1{M = 1} ≥ 2 − M, so the islands have total
probability at least 2 − Tg. Work on the sphere with antipodes
identified, giving total area 2π before normalization.

Fix a failed base with axes x,y,z. Its gap consists of four sectors
given by the coordinate signs up to global reversal. At an island
each of the three axes must have a selected perpendicular ray, called
a blocker. Otherwise one could add that axis to repair the base. This
also follows if that axis occurs in another base, since that base
already contains a selected ray. Fix one blocker per axis on the
island.

Reflect signs to put the sector in the positive octant. A blocker
of x has form (0,u,v) and its nonzero coordinates must have matching
signs. Indeed y,z ≤ 1/√2, so terms of opposite signs cannot beat
the threshold. A zero coefficient cannot beat it either. Thus we
can take u,v positive. Every x-blocker is eligible in precisely
two of the four sectors according to the relative sign of y,z.
The blockers for two different axes already determine a single
sector. In particular any one selection with a unique failure is
confined to one sector.

## The slice argument

Write c = 1/√2. Divide a sector according to the largest coordinate.
In the part where x = t is largest write

    (x,y,z) = (t, √(1−t²) cos θ, √(1−t²) sin θ).
    1/√3 ≤ t ≤ c,          |θ−π/4| ≤ w(t),
    w(t) = π/4 − acos(t/√(1−t²)).

The surface element is dt dθ. An x-blocker (0,cos φ,sin φ) is
selected just when

    |θ−φ| < β(t),          β(t) = acos(c/√(1−t²)).

With k available x-blockers this covers length at most
2 min(w(t), k β(t)). Put

    a(k) = (1/π) ∫[1/√3,c] min(w(t), k β(t)) dt,
    F(k) = 3 a(k).

Consequently, if kₓ,kᵧ,k_z blockers are available for the respective
axes in this sector, the probability of blocking all three is at most

    a(kₓ) + a(kᵧ) + a(k_z).                                      (1)

If any count is zero the probability is zero. One may count just the
blockers used in the islands under study, choosing one per axis per
island. Thus **h islands in one sector together have probability at
most F(h)**, even if the system has many more possible blockers.

## Optimal placements

For k ≥ 1 let t₀ be the unique point with w(t₀) = k β(t₀). The
left side increases from zero, the right side decreases to zero.
Set b = β(t₀). Use the k angles

    φⱼ = π/4 + (2j − k − 1)b,    1 ≤ j ≤ k.

At t₀ the k intervals exactly tile the allowed interval, ignoring
endpoints. Below t₀ the allowed interval shrinks while all blocker
intervals grow. Above t₀ the blocker intervals are disjoint and
contained in the allowed interval. Thus every slice attains its
upper bound.

Use the same symmetric set of angles for each of the three axes.
When x is largest and an x-blocker has u y + v z > c, the y-blocker
with u x + v z and the z-blocker with u y + v x also beat c.
Both exist because the angle list is symmetric under interchanging
the two coordinates. The other largest coordinates work by symmetry.
This proves

    f(k,k,k) = F(k)

for the local problem of covering one sector by blockers of all three
axes. No assertion about equality in (1) for unequal positive counts
is needed.

For one blocker the unique optimum has angle π/4 on every axis. Any
displacement loses a positive length at t₀ and on a neighbourhood
of t₀, and no other slice can recover it. The successful region is
then simply x+y, y+z, z+x > 1 in the positive octant of the sphere.
Its vertices are the permutations of (1,2,2)/3.

## Evaluation

Write s = √(1−2t₀²). Then β(t₀) = atan s and

    atan(s/t₀) + k atan s = π/4.

For the integral of w up to t₀ a primitive is
t w(t) + atan √(1−2t²). For β from t₀ to c a primitive is

    t β(t) + atan(t/√(1−2t²)) − asin(√2 t)/√2,

with its limiting value at c. The terms in t₀ cancel. This gives

    a(k) = k/4 − 1/6 − ((k²−1) atan s + k asin(s)/√2)/π.

In particular for k = 1 we have t₀ = 2/3 and s = 1/3. An independent
geometric evaluation uses the triangle above. Each arc on a 45°
circle subtends acos(7/9) at its cap axis, each exterior turn is
π/2 and each arc has geodesic curvature 1. Gauss–Bonnet gives area
π/2 − (3/√2) acos(7/9), agreeing with F(1) after division by 2π.

| k | F(k), rounded |
|---:|---:|
| 1 | 0.0205294642 |
| 2 | 0.0255343109 |
| 3 | 0.0274882148 |
| 4 | 0.0284504222 |
| 5 | 0.0289947305 |
| 10 | 0.0299105545 |
| ∞ | 0.0303300859 |

The functions a and F are increasing and concave directly from the
integrand, a minimum of two affine functions of k. Both vanish at
zero. This gives a simple cost for reusing a sector. With N islands
in L occupied sectors the total area fraction is bounded by

    (L−r) F(q) + r F(q+1),      N = q L + r,  0 ≤ r < L.           (2)

In particular one repetition already loses at least 2 F(1) − F(2)
against the estimate N F(1).

## Counts

| Bases | Islands required by F(1) |
|---:|---:|
| 9 | 45 |
| 10 | 39 |
| 11 | 33 |
| 12 | 27 |
| 13 | 21 |
| 14 | 15 |
| 15 | 9 |
| 16 | 3 |

At 10 and 11 bases the displayed minimum cannot afford even one
repetition by (2). Also, in one sector each other base supplies at
most one eligible blocker of a fixed axis. If it contains two rays
perpendicular to that axis they are orthogonal to each other, hence
of opposite relative signs. Thus at 11 bases we can use F(10) even
if there are many islands in a sector. Since 22 F(10) < 2−11g,
at least 23 sectors are needed.

As a check, nine bases would require at least 70 islands by (2)
since there are only 36 sectors. They are in fact impossible by a
direct count with [025b](../cap-cover/025b-seven-cannot-cover.md).
Every ray occurs in only one base, since the bases missing it force
it to zero and so number at least eight. Between two disjoint bases
there is at most one perpendicular pair. Two at the same end would
force a coincidence. Two with distinct ends would give a square.

Thus a given base has at most eight outside contacts across its three
axes. If an axis has m such contacts, its contribution in (1) summed
over sectors is at most

    2 a(⌊m/2⌋) + 2 a(⌈m/2⌉).

Indeed each of the two signs is used twice, and concavity favours
the most balanced split. The resulting bound is itself concave in
integer m by its successive differences. Thus eight contacts cost
most when distributed 3,3,2. Summing over the nine bases gives at
most 9 (8 F(1) + 4 F(2))/3, strictly less than 2−9g.

## Verification and further use

Run `python3 -B check.py` here with assertions enabled. It encloses
the monotone root in s by bisection and checks the strict comparisons
with the directed arithmetic of [002](../enclosures.py). The slice
bound and optimality proof do not require numerical optimization.

For the earlier S+ test one can take the least of (1), the bound in
[002](../cap-bound/002-sharp-cap-bound.md) when two axes have one
blocker each, and zero if any axis has none. The slice proof also
accepts fixed angular positions by using the actual union of the
intervals in place of its length bound. This retains angle information
that is lost by counting blockers alone.
