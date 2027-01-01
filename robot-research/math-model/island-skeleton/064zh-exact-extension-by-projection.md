# Exact extension by projection

Here all rays are real in dimension three. Fix finitely many
distinct pairwise nonorthogonal centres Aᵢ which we want to
set to zero. A star consists of a finite list of required
bases through a centre. We impose every perpendicular pair.
Prescribe a finite independent set S of ones disjoint from
the centres. Assume it already meets every listed basis off
the stars.

**Hand theorem.** Suppose the stars alone can be filled with
the centres zero. Then the only possible obstruction to keeping
S is a **zero** of

    Y · P_{iₘ} ⋯ P_{i₁} X,           X,Y ∈ S,    m ≥ 1,           (1)

along an available chain. Here X = Y is allowed and Pᵢ projects
orthogonally to Aᵢ⊥. Availability means that at each step the
projected ray belongs to a listed basis through that centre.

In particular, suppose the centres are coplanar. Then for
**every possible finite list** of star bases one can keep S
if and only if (1) is nonzero for every nonempty word. This
is a finite geometric test. For two centres the only obstruction
values in the slope coordinates below are the explicit powers
in (4). The tests permit negative as well as positive products.

This extends the one-prescription formula of
[056br](../base-types/056br-two-stars.md), the argument for
two blockers of [064k](064k-signs-after-any-deletion.md)
and the sufficient inequalities of
[064m §2](064m-five-for-one-miss.md).

## 1. Propagating the prescriptions

If a ray Z has to be chosen, project it onto the plane of
any centre. If the projection is in a pair of leaves there,
it too must be chosen. Indeed Z is perpendicular to the other
leaf. No projection vanishes. The starting rays are distinct
from the centres and a leaf is perpendicular to a centre,
so is never a centre.

Close S under these steps. Any available zero of (1)
contradicts independence. Conversely, if two arrivals are
perpendicular, follow the chain to one, then follow the
other chain **backwards**, taking partners. To see the reverse
step, suppose a forward step goes from Z to U in a pair U,V.
A ray perpendicular to U projects in that plane to V, which
is perpendicular to Z. Thus we get an available zero of (1).
The length is positive since S was independent.

If the closure is independent it meets every pair that has
a leaf perpendicular to any of its members. Consequently every
leaf of every pair still unhit is compatible with the closure.
Take the choices on those pairs from any filling of the stars
with centres zero. Their union with the closure gives the
desired filling. This also handles leaves shared between stars.

Thus the criterion is exact. If there are b listed star bases,
an obstruction when the stars themselves admit zero at the
centres can be found with m ≤ 2b. Take a shortest available
chain to a failure. A repeated arrival can be bypassed and
there are at most 2b different leaves.

When looking at **all possible** lists, any word giving a zero
can be made available simply by adjoining the basis of the
centre, the arrival and its perpendicular partner in the plane
at every step. This builds a finite obstruction with at most
m listed bases. Coincidences do not affect the implications.

## 2. A finite test for any number of coplanar centres

Let H be a common unit normal. In each plane take a unit Wᵢ
orthogonal to H. Each pair can be filled, without prescriptions,
by choosing the leaf of larger absolute H component, breaking
ties arbitrarily. Its squared component is at least 1/2.
Perpendicular choices require equality at both and H in their
span, so both planes coincide and we used the same pair.

Write h(X) = H·X and wᵢ(X) = Wᵢ·X. Projection preserves the
H component and multiplies the other component by Wᵢ·Wⱼ on
passing from plane i to plane j. Thus (1) is

    h(X)h(Y) + w_{i₁}(X) w_{iₘ}(Y) ∏_{j<m} (W_{iⱼ}·W_{iⱼ₊₁}).   (2)

Consecutive equal letters can be removed. No factor in the
product is zero. If h(X)h(Y) = 0 the only possible zero is from
a vanishing w at one end, in which case a single letter already
works. Otherwise use slopes tᵢ(X) = wᵢ(X)/h(X). For at least two
centres set p = max_{i≠j}|Wᵢ·Wⱼ| < 1. A failure requires

    p^{m−1} |t_{i₁}(X) t_{iₘ}(Y)| ≥ 1.                           (3)

This gives a finite range for every pair. A single centre
only needs words of length one.

In particular, for a selection missing one basis F, choose
one axis H of F, drop **all** its blockers and keep the other
selections. Add H to the prescriptions. All the dropped
centres are coplanar. H cannot be an endpoint of a zero,
since every prescription has nonzero H component. Thus in
an uncolourable system each of the three axes of F gives a
projection equation (1) **entirely among the original ones**.
The same reasoning applies to restoring a deleted ray H at
one, starting from any colouring after deletion.

## 3. Two centres

Orient W₁,W₂ with p = W₁·W₂ > 0. For prescriptions of nonzero
height, universal extension fails exactly at

    tᵢ(X) tᵢ(Y) = −p^{−2j}             or
    tᵢ(X) tₖ(Y) = −p^{−(2j+1)},    i ≠ k,       j = 0,1,2,… .     (4)

Indeed the words alternate. The first equation uses 2j+1
bases, the second 2j+2, before removing any repetitions.
Height zero was dealt with separately in §2.

For a short **sufficient** test, form the numbers

    tᵢ(X) tᵢ(Y),      p tᵢ(X) tₖ(Y)   for i ≠ k.

If all are **greater than −1/p²** and none equals −1, we
can fill both stars. This often permits larger slopes than
the strict sector test of [064m](064m-five-for-one-miss.md),
which requires all the numbers to be greater than −1.

For example, take p = 1/2 and prescribe H+2W₁ and H−W₁.
These have product −1 and are compatible. Their cross products
of slopes in the displayed test are −2 and −1/2, so the short
test works for arbitrarily many bases. No narrow interval in
the first plane contains H and both prescribed rays. The
interval through H between slopes −1 and 2 exceeds 90°.

## 4. Where the initial filling comes from

For three spanning centres whose three pair normals admit
strictly positive mutual products after choices of signs,
[064zd](064zd-three-stars-by-inner-products.md) with no
prescriptions supplies the initial filling. Hence §1 gives
the same universal nonvanishing criterion there, although
(2) uses coplanarity. In general the hypothesis about the
stars alone matters. [056bs](../base-types/056bs-three-centres.md)
has six bases through three centres which already forbid all
three zeros in the absence of any prescriptions.
