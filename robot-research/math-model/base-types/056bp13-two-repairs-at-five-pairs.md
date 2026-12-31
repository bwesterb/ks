# Two repairs at five binary pairs need 26 contacts

Work with nine listed orthogonal bases of real rays in
dimension three and all perpendicular pairs. Suppose a
prescribed pole cannot receive one. It is absent from
the nine bases by [027c](../zero-arcs/027c-nine-required.md).
Dropping its perpendicular rays leaves binary pairs and
full triples. As in
[056ae](056ae-blockers-on-both-sides.md), call an active
ray a blocker of a slot if perpendicular to the slot and
occurring in a basis disjoint from that slot's basis.
Orient active rays towards the pole. A repair is available
on one side of a pair's plane if one endpoint lacks a
blocker on that side. Count one repair per pair per side.

**Theorem, computer-assisted.** Suppose there are **five**
binary pairs. If two repairs are available, even on opposite
sides of one pair, there are at least **26 distinct active
contacts**. A contact is a perpendicular pair with occurrences
in disjoint original bases.

This improves 25 in 056ae. One may discard perpendicularities
outside listed bases if they involve only active rays and
impossibility persists. One may also work with the formal
slots of [056al](056al-splitting-repeated-slots.md), counting
contacts of slots when that problem is impossible. In §4
we apply the extra unit to ten bases on 26 rays.

## 1. Using the fourth arc table with repairs

Use [table 4](../zero-arcs/arcs4.txt) with the notation of
[027b](../zero-arcs/027b-eight-contexts.md). Its integer
checker gives

    P = 100000000014,    L = 89000341586,
    B = 88788620592,     C = 445812166.

As in 056ae choose a row with probability p/P and a
uniform azimuth around the pole. Select each active
ray whose arc covers it. The preliminary probabilities
of meeting a full and binary context are at least L/P
and B/P. The ordinary contact cost is at most C/P.

Keep the two repairs of 056ae §3. For each chosen pair,
on its gap on the chosen side add its deficient endpoint.
This is the free gap. The other gap is blocked. Each
repair halves one pair's miss probability, or the two
repairs eliminate the miss entirely if on the same pair.
No endpoint lacks all blockers by the omission
argument of 056ae §1. As in 056ae, if all contexts are met and no contact has
both ends used we get a colouring. A contact made by
a newly added endpoint uses a blocker at that pair.
These arguments also apply when the endpoints repeat,
as in [056by §2](056by-six-pairs-in-two-planes.md).

In a row of weight p use normalized half-width λ(c) at
height c, in units of π. For positive activation e/48
set λ to one at and above 1−e/48, as in 056ae. At the
other end λ vanishes up to and including activation.
These extensions do not increase contact cost. As in
056al §4, on the central interval take Ω to be the
greatest drop of pλ and J its greatest downward slope
magnitude. The checked inequalities are

    Ω ≤ .09p,       J Ω ≤ .60²p².

For perpendicular rays at heights c,d take q = 1−c−d
and let D be the separation in units of π. Then

    λ(d) − λ(1−c) ≤ min(.09, .60√q) ≤ 1−D.

Indeed 1−D ≥ 2 arctan(√q)/π. Use arctan t ≥ t−t³/3
up to t = 1/5, and monotonicity above that value.
This proves (2) of 056al, so that a clash involving
an original selection and an addition is already covered
by the ordinary contact estimate.

## 2. A joint price for the two added endpoints

The only remaining possible cost is a contact between
the two added endpoints. Their pair contexts then differ
since the gaps of one pair are disjoint. The contact is
unique between these contexts. Let c,d be the two heights
and put

    a = λ(c),    b = λ(1−c),    j = λ(d),    k = λ(1−d).

All letters here refer to one table row. First bound a
clash at this contact with at least one endpoint selected
originally. By 056ae §3 the cost is at most

    Q = max(0, (a+j−D)/2, a+j−1).

Such a clash also requires **each** endpoint to be used.
The use probabilities after adding the two free gaps
therefore yield a second bound, giving the price

    Q′ = min(Q, a + (1−a−b)₊/2, j + (1−j−k)₊/2).

If a positive activation threshold excludes one endpoint,
its pair has no gap and this price is zero.

Write

    I(s) = max(0, min(1−b, s−j) − max(a, s+k−1)).

By 056ae §3 the free gaps intersect in length I(2−D)
and the blocked gaps intersect in length I(D). This
also holds if a gap is empty. The two pair misses were
charged separately. We can subtract the intersection of
their blocked gaps when bounding the probability of their
union. The full charge for this contact can therefore use

    Q′ + (I(2−D) − I(D))/2.                                  (1)

The **signed** correction is important. An excess of
one free intersection can be paid by blocked intersections
in other rows. We prove that the sum of (1) with weights
p is at most C, even though table 4 has nonmonotone widths.

In consequence, if m is the number of contacts, the union
bound gives

    4L + 4B − 7P ≤ m C.

But the left side exceeds 25C by 10,544,464.

## 3. Integer verification

Run the [checker](joint_repair.py) here with assertions
enabled. It uses [slot_arcs.py](slot_arcs.py) and the
original [checker](../zero-arcs/check.py) of 027b.

    python3 -B joint_repair.py

For a fixed table row define

    g(t) = p (λ(t/48) − λ(1−t/48)).

The midpoint comparison of 056ae gives I(2−D) ≤ I(D)
whenever g(48c)+g(48d) ≤ 0. For every row except the
one with activation zero, g is nondecreasing, as checked
at the knots before extending the end intervals. In
particular no correction can be positive there.

Take c ≥ d by symmetry and change coordinates to

    y = 48d,        z = 48(1−c).

Thus 0 ≤ y ≤ z and y+z ≤ 48. A positive correction
requires g(y) > g(z) in the row of activation zero.
If that fails then the ordinary estimate on the sum
of Q from 027b suffices.

On the remaining boxes bound (1) directly. Start with
unit squares in y,z, then bisect both coordinates.
Widths on each axis are affine between successive
knots. D is nondecreasing in y and nonincreasing in z,
so use the two relevant corners and take one as the
upper bound if a corner exits at y ≥ z. Use 027b's
fixed-point lower bound and its reciprocal construction
with rounding reversed for the upper bound. In particular
the allowance of 700 scaled units in the arctangent covers
the error less than 600 and the rounding of its argument.

Use upper bounds on a,j and lower bounds on b,k,D for
Q′. Take an upper bound on I(2−D) and a lower bound
on I(D) by the displayed max and min formula. Bound
the difference also by zero where g is nondecreasing.
At activation take the larger of zero and the bound for
the open cell. The checker scales the sum by twice
the product of the dyadic denominator and the precision
of 027b. The run visits 3,241 boxes and bounds 2,495
directly, to maximum bisection depth six.

## 4. Every mate at 26 rays

**Corollary.** In a union of 26 distinct real rays with
exactly ten geometric bases forcing u to one, prescribe
any mate v of u at one and omit its wing, meaning the
basis they share. In the nine remaining bases **at most
one pair can need a repair**, and even then one side
has blockers at both endpoints. This extends
[056bp12](056bp12-one-repair-per-mate.md) from 25 to 26.
One may discard the same kinds of edges as there.

Use the notation of 056bp12. The multiplicity q of u is
one or two. Its neighbours are private, so there are
10−q rows outside the wings with 5−q excess occurrences.
The incidence forest and slot argument still apply.
Each early choice of the pole v gives

    k = d(v) + q − 1

binary pairs. Here 1 ≤ k ≤ 6 by 056bp6 when q = 2.
When q = 1 use [056am](056am-two-full-triples.md)
for the upper bound. With no anchor at v one could
select v on a colouring of the nine rows, available by
[057c](../type-costs/057c-one-and-two-terminal-table.md),
so k ≥ 1.
Each anchor occurs at most twice by 056bp10 as before.

If there is a nontrivial component after removing rows
incident to fewer than two repeated rays, the two-leaf
argument of 056bp12 gives two surplus losses. If all
repeated rays are isolated, write p for the number of
repeated rays anchored at v. There are at least 5−q−p
surplus losses in this case, since the p anchored rays
each have just two occurrences. Let s denote the number
of surplus losses guaranteed this way. As in 056bp12,

    m ≤ binomial(10−q,2) − (5−q) − d(v) − s + 6(q−1)
      = 32 − k − s.

Indeed for q = 1 there is no other wing. Otherwise the
other wing contributes at most six after paying for
missing contacts between rows.

| k | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Upper bound when s ≥ 2 | 29 | 28 | 27 | 26 | 25 | 24 |
| Two repairs require | 32 | 30 | 29 | 27 | 26 | 27 |

The lower bounds are 056ae, §§1–3 here, and 056by as
in 056bp12. To have s < 2 requires p ≥ 4−q and
d(v) ≥ 2p. At k = 6 even s = 0 suffices. This leaves
only q = 2, d(v) = 4, p = 2 and k = 5. The label
multiplicities then are 2,2,1. Two repairs require at
least 29 contacts by
[056by10](056by10-stronger-shared-gaps.md), impossible
even at s = 0.

In particular the application to deleting two source
bases in 056bp12 also works when those bases have
n−26 private slots in total.
