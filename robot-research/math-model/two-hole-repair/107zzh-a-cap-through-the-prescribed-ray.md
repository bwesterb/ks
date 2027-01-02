# A single cap containing the prescribed direction

Take arbitrary real rays in dimension three. Fix any direction u,
possibly external, using unit representatives. For a unit pole q
write C(q) for the open cap |q·x| > 1/√2, viewed projectively.

**Theorem, by hand.** There is a random pole q with u in C(q)
almost surely and, simultaneously for every x not perpendicular
to u,

    Pr(x in C(q)) > (11/13) (u·x)².                              (1)

Consequently, if **at most thirteen required bases omit u**,
one open cap containing u hits all but at most one required
basis. There is no bound on the number of rays or the number
of bases through u. This includes every shared ray at fifteen
bases and every threefold ray at sixteen.

For each of t ≤ 13 bases off u, the three events are disjoint
and their squared projections sum to one. For t > 0 the expected
number of hits is strictly above 11t/13 ≥ t−2. Every other
required basis is automatic. This works unchanged with
multiplicities, so one may also protect 13−t of the t bases
by counting them twice when 7 ≤ t ≤ 13.

At fourteen total bases in an uncolourable family
[039e](../islands/039e-every-direction.md) also handles
an external u. The spectral
bound of [107zi](107zi-a-spectral-bound.md) allowed removing
points of an ordinary cap to include u. Here the entire choice
lies in one ordinary cap. For a general independent selection
the larger threshold of [107zm](107zm-fifteen-bases-off-a-choice.md)
still applies.

## 1. Integrate along the moving circle

Set c = 1/√2. On the unit sphere give q density proportional to

    f(u·q),         f(h) = √max(0,h/c−1).

The normalization for area measure is 2πJ where

    J = ∫ from c to 1 of f(h) dh = (2c/3)(√2−1)^(3/2).

Orient x toward u. On the support u·q > c, the only way x can
belong to C(q) is q·x > c. Write α for the angle between u,x
and set

    s = cos² α,         t = tan(α/2),         s = ((1−t²)/(1+t²))².

Let P(s) be the inclusion probability. For 0 < α < π/2,
differentiate the mass of q·x > c as x moves directly away from
u at unit speed. The boundary circle has radius c. Let φ be
its azimuth about x from the tangent toward u. The outward
normal speed is −cos φ. Indeed the derivative of q·x at fixed q
on the boundary is −c cos φ, and its spherical gradient has
length c there. The density is continuous, so integrating this
speed times the density along the circle gives the derivative.

On the boundary, with w = cos φ,

    u·q = c(cos α + sin α w),       f(u·q) = √(sin α) √max(0,w−t).

Thus

    −dP/dα = c √(sin α)/(πJ) ∫ₜ¹ w √(w−t)/√(1−w²) dw.

Substitute w = t+(1−t)y and write v = (1−t)(1−y)/2.
Use the probability density (2/π)√(y/(1−y)) on 0 < y < 1.
After dividing by 2 sin α cos α we obtain

    dP/ds = β (1+t²)^(3/2) / ((1+t)√t)
                 · E [(1−2v)/√(1−v)],               β = c/(8J).

## 2. A lower comparison function

Since 0 ≤ v ≤ 1/2, replace 1/√(1−v) by its lower bound
1+v/2+3v²/8. The moments of 1−y of orders one, two, three
are 1/4, 1/8, 5/64 by the sine substitution y = sin² θ.
The expectation is bounded below by

    H(t) = 1−3(1−t)/16−5(1−t)²/256−15(1−t)³/2048.

Compare P(s) with

    B(s) = s(11/13 + R(t)),
    R(t) = (4−9t)²(6+27t−23t²)/2048 ≥ 0.

The derivative of the comparison function is the polynomial

    U(t) = 11/13 + R(t) − (1−t⁴)R′(t)/(8t)

since R′(0) = 0. Now β² = 9(7+5√2)/256 > 12663/25600.
It suffices for P′(s) > U(t) to have

    D(t) = (12663/25600)(1+t²)³ H(t)² − t(1+t)² U(t)² > 0.

A short integer check gives this on the whole unit interval.
For a = 0,1,2,3 substitute t = (a+(a+1)z)/(4+4z) into D
and multiply by

    2048² · 25600 · 13² · (4+4z)^15.

The least coefficients in these four polynomials are, in order,

    1560995870270763185600
      32494533246104371200
      32494533246104371200
      67441191891604171200

See [cap_height.py](cap_height.py) for the expansions. Taking
z ≥ 0 and including the leading coefficients covers the four
closed quarters. Since P(0) = B(0) = 0, comparison of the
derivatives and continuity at the endpoints prove (1).
