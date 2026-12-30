# The sharp constant for two neighbours in the cap rule

[Round 36](../../notebook/36-the-cap-rule.md) used h ≤ k/2 in Lean.
[Round 37, §7](../../notebook/37-squeezing.md) reduced h to one angle
and gave a computed bound 0.0226. Here is the maximiser, with a proof
and an enclosure 0.02237790 < h < 0.02237810. For integer certificates
one can use **223781 / 10000000**. No new graph census is claimed.

Let c = 1/√2. A uniformly random unit vector p is near a line if its
absolute dot product with a unit representative exceeds c. The event is
that none of the coordinate axes is near, while both u perpendicular
to the x axis and w perpendicular to the y axis are near.

## Symmetry is optimal

Orient u,w with positive z and reflect axes to make their other entries
positive. A zero component beyond the prescribed zeros makes the event
empty. Write u = (0,s,b), s = √(1−b²), and w = (s',0,b') similarly.
In the event, |x|,|y|,|z| ≤ c, so the two terms in each near test
must have matching signs. It suffices to integrate in the positive
octant and double.

At z = t in [0,c] put R = √(1−t²), x = R cos θ, y = R sin θ.
We need y > (c−bt)/s and x > (c−b't)/s'. These already imply
x,y ≤ c by Cauchy-Schwarz, e.g. sy+bt > c implies y²+t² > 1/2.
With F_b(t) = asin(min(1,(c−bt)/(sR))) the length in θ is

    [π/2 − F_b(t) − F_b'(t)]₊

where the last subscript denotes the parameter b'. This is at most
the average of the two lengths obtained by repeating one parameter,
by convexity of positive part. Since area is dθ dt, the maximum occurs
for equal parameters. The half with x ≥ y then has length π/4−F_b(t)
when positive. Its lower threshold is

    L = b/(√2+s).

Indeed it requires sR/√2 + bt > c. Squaring gives roots L and
U = b/(√2−s). Set M = min(U,c). Testing t = c gives M = c
exactly for b ≥ 1/3 in the open parameter range 0 < b < 1.
For b < 1/3 the range is L < t < U.

## Optimising the remaining angle

There are two octants and two halves per octant, so the probability is

    J(b) = (1/π) ∫[L,M] (π/4 − F_b(t)) dt.

At a moving endpoint the integrand vanishes. Differentiating gives

    π s² J'(b) = ∫[L,M] (t−cb)/√D(t) dt = √D(L) − √D(M),
    D(t) = s²/2 − (t−cb)² = s²(1−t²) − (c−bt)².

The integrand is smooth here since the asin argument is at most 1/√2.
When M = U, D at either endpoint t is s²(1−t²)/2, proving increase.
When M = c the derivative has the sign of c+L−2cb. This is positive
through b = 1/2. Above 1/2 its sign is that of

    2(1−b) − (2b−1)²(1+b),

by multiplying by √2(√2+s), moving the term (2b−1)s across and
squaring positive quantities. The first term strictly decreases and
the subtracted term strictly increases. The unique optimum is therefore

    0.76068985 < b* < 0.76068986.

The two neighbours have the same absolute z coefficient b*. Their
mutual angle has cosine (b*)². The endpoints b = 0,1 give zero area.

## Closed form at the optimum

For an independent way to evaluate the integral, use the spherical
triangle with walls x ≥ y, sy+bz ≥ c, z ≤ c. In the positive octant
its vertices are

    P = (r,r,L),  r = √((1−L²)/2),
    Q = (√(c²−y²),y,c),  y = c(1−b)/s,
    W = (1/2,1/2,c).

There are no coordinate-plane edges since L > 0 and y > 0.
The three exterior angles are acos(−s), acos(1−2b), π/2,
from dot products of the inward unit tangent normals. For example
at P the normals are (1,−1,0)/√2 and (u−cP)/c.
The small circle arcs PQ and QW subtend angles

    φ = acos(2 P·Q − 1),     ψ = π/4 − asin(y/c)

at their respective circle centres. These are minor arcs. PQ lies
on the positive-x half of its circle and QW in the first quadrant.
Their signed geodesic curvature integrals are cφ and −cψ
(the triangle is outside the north cap). Gauss–Bonnet now gives

    h = J(b*) = (3π/2 − acos(−s) − acos(1−2b*) − c(φ−ψ))/π.

[check.py](check.py) encloses the root by signs and evaluates this
formula with directed integer arithmetic. This checks the constants
in the hand proof, not the proof itself.

For the example in round 37, one k and ten h cost less than
0.05072 + 10 · 0.0223781 = 0.274501, below 1−1/√2.
One k and eleven h still exceed the budget at the separate sharp
constants. To improve that case, try using the parameter dependence
above when several events share a neighbour and base.
