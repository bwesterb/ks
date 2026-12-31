# A convex part of a basis gap spans at most 45 degrees

**Theorem.** A great-circle arc contained in the open gap of
a real orthogonal basis has length at most π/4. The supremum
is sharp. In particular every island of [038](038-sharp-island-area.md)
has diameter at most 45°, and a uniform random pole on any
projective line belongs to that island with probability at
most 1/4.

This improves the 60° diameter used in
[039c](039c-expanding-islands.md). That was a bound for an
entire sector, which need not be geodesically convex. The new bound also
applies to [maximum islands](039f-weighted-maxima.md)
with several failures, since each has at least one missed basis.

## 1. The arc

Use basis coordinates, and write c = 1/√2. In the open gap
all absolute coordinates are below c. None is zero, since
the other two squares would have to sum to one. Reflect signs
to arrange that all coordinates are positive.

Take a closed subarc of length d inside the gap, parametrized
at unit speed. It is shorter than π/2 since every pair of
points in the open octant has positive dot product. If r is
a unit normal to the great circle, the coordinate functions
are sinusoids of amplitudes Rᵢ = √(1−rᵢ²).

Every coordinate with Rᵢ ≥ c is strictly monotone there. At a
stationary point it would be ±Rᵢ. If two such coordinates
move in the same direction, arrange by reversal that both
increase. If d ≥ π/4 then each of their starting values is
strictly below c cos d ≤ 1/2. Indeed the starting value equals
the final value times cos d minus the final derivative times
sin d. The third coordinate would be above c.

This settles the case when every Rᵢ ≥ c. Otherwise label the
coordinates so that R₃ < c. The other two amplitudes exceed c
and it remains to consider opposite motion in those two.
Write s = r₁² and t = r₂². Thus s+t ≤ 1/2. With the first
coordinate increasing and the second decreasing their values
at arc parameter u can be written

    R₁ cos(d+α−u),          R₂ cos(β+u),         0 ≤ u ≤ d,

with d+α and d+β below π/2 and

    α > atan √(1−2s),        β > atan √(1−2t).

These last bounds come from the larger value of each coordinate
being below c. The inner product of the projections of the first
two basis vectors to the great-circle plane gives

    R₁ R₂ cos(d+α+β) = −r₁ r₂.

Since d+α+β < π,

    d < acos(−√(st/((1−s)(1−t))))
        − atan √(1−2s) − atan √(1−2t).

The right side increases in both variables, so take s+t = 1/2.
Put a = √(1−2s), b = √(1−2t). Then a²+b² = 1. Comparing the
cosines of the first angle and π/4 + atan a + atan b shows
the right side is at most π/4 exactly when

    a+b ≥ 1+(√2−1)ab.

This follows from a+b−1 = 2ab/(1+a+b). This proves the bound.
Equality in the sense of a supremum occurs on the open arc
(c cos u, c cos u, sin u) for 0 < u < π/4.

## 2. Consequences

By [038b §1](038b-touching-islands.md), a lift of an island
is a geodesically convex intersection of open spherical caps.
Each shorter arc stays in the same missed basis gap. On any
projective line its intersection therefore has length at most
π/4 out of π.

In the lens argument of [039c §3](039c-expanding-islands.md),
two possible intersecting lifts would imply two points on
opposite lifts of the second island at distance below 4r+45°.
Their distance is at least 135°. Thus the one-lens bound and
the pair-count argument there continue to hold up to **2r = 45°**.
