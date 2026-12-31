# Three signed winners and a private base at eleven

**Theorem.** In an uncolourable family of real rays in dimension
three with exactly **eleven geometric bases**, every basis whose
rays occur just once has a ray of degree at least four. Degree
counts all perpendicular neighbours. There is **no order bound**.

In particular the structural conclusions of
[055e §3](../pentagon-types/055e-separated-targets.md) on the
targets of private degree-three rays hold at all orders.
This extends [055f](../pentagon-types/055f-cubic-through-thirty-one.md).
The new argument uses a simple sign restriction on two winners.
Its inputs include the computer-assisted results of
[057i](../frame-cliques/057i-nine-disjoint-bases.md) and
[057j](057j-ten-bases-cannot-force-a-clifton-pair.md).

## 1. A contact with specified relative sign

Choose p uniformly on the sphere and call |p·x| the strength
of a unit vector x. The strongest ray wins its base. Ignore ties
and zero projections, which have measure zero.

Fix perpendicular unit vectors x,e in specified orthonormal
bases X,E respectively. Let A = 155524 in units of 10⁻⁷.
Then

    10⁷ Pr[x wins X, e wins E, (p·x)(p·e) > 0] ≤ A.          (1)

Indeed if x is weaker we need x to win X and lose to e.
The usual one-blocker estimate is A before specifying the sign,
by [036 §2](../frame-average/036-ten-bases-always-colour.md)
and [046f §2](../winner-backup/046f-both-mates-and-high-rays.md).
With f(t) = 2 asin(sin(t/2)/√2)/π, this is the bound

    10⁷ [f(β)+f(π/2−β)−1/3] ≤ 10⁷ [2f(π/4)−1/3] ≤ A,

where β is the angle in x⊥ from e to the nearer mate.
Reflection in x⊥ preserves the win of x and both strengths,
but reverses the relative sign. Hence half the bound suffices.
We dropped the requirement that e win E before reflecting.
The case with e weaker costs the other A/2.

If x is allowed to win **either of two bases**, keep the single
bound A/2 when e is weaker. With x weaker the two-base bound
with one blocker is 234938 by
[046f §2](../winner-backup/046f-both-mates-and-high-rays.md),
again halved by reflection. Thus A in (1) becomes

    (155524+234938)/2 = 195231.                               (2)

## 2. Three winners

Suppose a private base E has all three degrees at most three.
Delete its rays and discard unused rays. By
[055d §1](../pentagon-types/055d-three-forced-winners.md) the
remaining ten bases B force three distinct rays xᵢ to one, each
perpendicular to the corresponding eᵢ of E. Indeed each eᵢ must
have an extra neighbour in B and that neighbour must be selected
in every colouring, or we could restore E by selecting eᵢ. These
are unique by degree and distinct by the common normal property.

Every ray of B has multiplicity one or two by
[027c](../zero-arcs/027c-nine-required.md) applied before deletion.
By 057j,

    |xᵢ·xⱼ| > 1/3 for each i ≠ j.

Suppose all three xᵢ win some incident base. Orient each xᵢ toward
p. Their projections are at least 1/√3, so all pairwise inner
products are at least −1/3. Thus they are positive, fixing
these orientations up to simultaneous reversal. If no such
orientation exists there is no joint event. Otherwise fix it
once, allowing a reversal of p.

In coordinates E each pair xᵢ,xⱼ shares only one nonzero
coordinate. Orient the axes so all these coordinates are
positive. As in 055d §2, every coordinate of p must be positive
too. Indeed if pᵢ ≤ 0 and b,c are the ith coordinates of the
other two winners, the remaining two coordinates of p have sum
of squares at least

    (1/(1−b²)+1/(1−c²))/3 ≥ 2/(3(1−bc)) > 1

since bc > 1/3.

In particular, whichever eᵢ wins E has the **same projection
sign** as xᵢ in the fixed orientations. This property also holds
before reversing p. Write J for the probability of the three
wins and h for the number of rays occurring twice in B.
Apply (1) or (2) to each possible winner of E. For h ≤ 1,

    10⁷ J ≤ 3·155524 + 39707 h = 466572 + 39707 h.              (3)

## 3. Completing the contact count

By 055f the family before deletion has at least 32 rays even
after all rays outside the eleven bases are discarded. Hence B
has at least 29 covered rays, so h ≤ 1.

Apply the comparison and transfer calculation of 057j §§1–4 to
these ten bases **without** a virtual contact. Treat every ray
as a nonterminal. If there is no conflict the selection is a
colouring, so all three xᵢ have won. Thus 10⁷ J is added to the
right of 057j (3). Its ordinary prices, contact identity and
lower bounds on missing contacts U all apply. The private and
centre degree bounds needed for these prices follow from
[055c §1](../pentagon-types/055c-ten-bases-cannot-force-a-clifton-pair.md)
using any two forced ones, independently of their angle.

This gives

    10⁷ ≤ 10⁷ J + 78750 + 15850 U + (30−2h)·199220
          + 300000 h + 2·44920(45−h−U).

The coefficient of U is negative. The two rows using (3) are

| h | U at least | Joint cost at most | Total at most |
|---:|---:|---:|---:|
| 0 | 8 | 466572 | 9972802 |
| 1 | 6 | 506279 | 9972209 |

This proves the theorem without any new numerical search.
