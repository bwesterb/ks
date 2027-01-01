# Pair the largest projection height with the smallest

Take a finite family of distinct real rays in three dimensions.
List required orthonormal bases with positive integral weights.
Count a basis as often as its weight. An independent selection
contains no perpendicular pair. Let T be the total basis count,
and d the minimum number of bases missed by any selection.

Fix **any** unit pole p, inside or outside the system. Write
h(x) = |p·x| for a unit representative of x. Use the same
convention as [103](103-an-extra-choice-on-every-circle.md).
Active means 0 < h < 1. Put

* b = number of bases through p,
* t = number with three active rays,
* k = number with two active rays.

These exhaust the bases. In the last case the remaining ray
is perpendicular to p and the active pair spans p. Put U = t+k.
Consider selections confined to active rays, adding p if present.
Let dₚ be their least possible number of misses, so dₚ ≥ d.
For generic p we have dₚ = d.

## 1. The height test

List all active occurrences in the bases with multiplicities
and sort their heights

    h₁ ≤ h₂ ≤ … ≤ hₘ,       m = 3t+2k,       hᵢ* = h_{m+1−i}.

Use radians, and set

    D(h,u) = π/2 + asin(hu / √((1−h²)(1−u²))),
    F(h) = atan √(2h/(1−h)).

**Theorem, by hand.** Every hᵢ²+(hᵢ*)² is at most one, and

    U − dₚ ≥ Σᵢ D(hᵢ,hᵢ*) / (2π)
           ≥ Σᵢ F(hᵢ) / π + Σᵢ (hᵢ+hᵢ*−1)² / (4π).             (1)

In the last sum the coefficient of a term with hᵢ+hᵢ* > 1
can be multiplied by 2√2. The left side is an integer.

The first term at the right is the mean number hit away from
p by the 45° caps of 103 as their centres run around the circle
at 45° from p. Thus in a KS family the **mean number missed**
in this sweep, after adding p whenever present, is at least

    1 + Σᵢ (hᵢ+hᵢ*−1)² / (4π).

For the raw cap also add b. All rays perpendicular to p stay
outside an open cap in the sweep. The gain uses just a sorted
list at one pole. It vanishes only if the multiset of active
heights is invariant under h ↦ 1−h. No judgement about the
separation of distant bases or about generic placement is needed.

In particular, to force a colouring it suffices to find one p
with the first sum of (1) **strictly above U−1**. The following
proof also gives a way to construct a selection attaining the
rounded bound.

## 2. Why opposite ranks give a lower bound

Orient each active ray towards p and take its projected azimuth.
Each full active triple makes a directed triangle around the
circle and each spanning pair makes a directed two-cycle. The
positive turn θ(x,y) on a perpendicular pair satisfies

    θ(x,y) ≥ D(h(x),h(y)),

by the projected cosine formula of
[102](../alternating-rings/102-exact-visits-and-a-single-ring.md).
This includes a turn of π when p lies in the span. On a
directed triangle each turn is less than π as the other two
are greater than π/2.

Here is the exact visit argument from
[102c](../alternating-rings/102c-a-minimum-over-circular-orders.md)
in this special case. Give a ray x one outgoing and one incoming
place per active occurrence. Match outgoing to incoming places
on perpendicular pairs. A matching exists by the triangles and
two-cycles. Cut the circle at a generic point and give an arrow
cost c(x,y) = 1 if it crosses the cut and 0 otherwise. Its turn
is αᵧ−αₓ+2πc(x,y), where the azimuths start at the cut. In
a matching the azimuths cancel, so the total turn divided by
2π is exactly its cost.

A minimum-cost matching has integral prices l(x),r(y) with

    l(x)+r(y) ≤ c(x,y)

on perpendicular pairs, tight on the arrows used. To see this,
put arcs from left x to right y of length c(x,y), and reverse
the used ones as well with negative lengths. A negative cycle
would let us replace one copy of each reversed arrow to reduce
the cost. Take integer shortest distances from an extra source
with zero arcs to all vertices. Set l to minus the left distance
and r to the right distance. This uses one vertex per ray on
each side, with parallel uses permitted.

Write s(x)=l(x)+r(x). On every edge s(x)+s(y) ≤ 1 by the two
inequalities. The rays with s(x)>0 are independent. In each
active triangle or pair the sum of s is at most one by its
directed cycle, and at most zero if missed. Consequently the
number hit is at least the sum of s over active occurrences,
exactly the minimum matching cost. Ignore rays with no places.

Now forget which rays could be matched and keep only heights.
The matching pairs two copies of the sorted list, with every
matched square sum at most one. If h ≤ H and u ≤ V with
H²+V² ≤ 1, replacing (h,u),(H,V) by (h,V),(H,u) preserves
feasibility and does not increase total D. Indeed

    ∂²D / ∂h ∂u = (1−h²−u²)^(−3/2) > 0                         (2)

in the interior, and the inequality extends by continuity.
Such exchanges sort the second list in decreasing order. This
proves the first inequality of (1), including feasibility at
opposite ranks.

## 3. The exact gain over caps

As in [103a](103a-rational-switch-chains.md),

    D(h,1−h) = F(h)+F(1−h).

Also D₁(h,1−h) = 1/((1+h)√(2h(1−h))) = F′(h).
Thus D(h,u)−F(h)−F(u) is exactly the integral of (2) over
the right triangle with vertices

    (h,u),      (h,1−h),      (1−u,u).

For h+u>1 integrate first in the second variable from 1−a
to u and then over a from 1−u to h. For h+u<1 both directions
reverse. The triangle is inside the closed quarter disk by
convexity. Boundary values follow by limits. Its area is
(h+u−1)²/2. The integrand is at least one, and at least 2√2
on the side a+v ≥ 1. Sum over the opposite-rank pairs.
This proves the second inequality and the improved coefficient.

## 4. A product version using only full triples

Suppose m>0. Put z(h)=h/√(1−h²). Then

    ( ∏_{full active B} ∏_{x in B} z(h(x))² )^(1/m)
       ≤ sin(π(t+2k−4dₚ)/(2m)).                                  (3)

Indeed asin(exp s) is convex for s ≤ 0. Apply it in the first
inequality of (1) to the m logarithms of z(hᵢ)z(hᵢ*). Each
spanning pair has height square sum one, so its factors cancel.
The angle on the right lies in (0,π/2] by (1).

At a generic pole of an uncolourable family this becomes

    ( ∏_x (h(x)²/(1−h(x)²))^r(x) )^(1/(3T))
       ≤ sin(π/6 − 2π/(3T)),

where r(x) counts occurrences. At a special pole the form
(3) avoids infinities and retains the actual costs of spanning
pairs. For example, with only spanning pairs the left side is
one and dₚ must be zero.
