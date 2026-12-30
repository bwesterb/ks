# A forced zero with one untouched base needs at least ten bases

**Hand theorem.** Fix a ray v in real dimension three and require a 1
in each of some specified orthogonal triples missing v. Impose at most
one 1 on every orthogonal pair. If exactly one specified triple has no
ray perpendicular to v, and v cannot be 1, there are at least **nine**
other specified triples. They can share rays, and the set may contain
additional orthogonalities.

This addresses one case of [round 32](../../notebook/32-forcing-a-zero.md).
It does not settle the cases with several untouched triples. In a KS
system the frame lemma already guarantees at least four untouched
triples when *all* triples missing v are specified. The result here
applies to smaller forcing subfamilies. The examples of
[round 38](../../notebook/38-all-angles-at-once.md) have four untouched
triples and do not show sharpness here. This is a draft hand proof.
The small rational checks are in [check.py](check.py).

## Touched bases are planar projections

Set v to 1 and take it as the vertical axis. All horizontal rays get 0.
Represent every other ray uniquely by (p,1) with p in the plane.
Orthogonality means p·q = −1. A touched triple (one horizontal ray)
requires one of two options, with planar vectors y and −y/|y|², as
both must be perpendicular to the horizontal ray. Distinct touched
triples cannot share an option, since one option determines the other
and the horizontal ray.

Call the longer planar option low and the shorter high, breaking ties
arbitrarily. Thus each low has length at least 1. Different highs
cannot conflict since their lengths are at most 1, and equality in a
conflict would make them the options of the same pair.

Try a root r from the untouched triple as a 1. Every time a chosen
p conflicts with the high opposite a low y, select y. This is exactly

    p·y = |y|²,    i.e.    y is the orthogonal projection of p onto ℝy.

The step strictly decreases length unless p = y. Thus order all lows
by decreasing length, breaking ties arbitrarily. Every nontrivial
step between lows goes forward. If a root itself equals a low, count
it as reached by one trivial projection. If it equals a high, it has
length at most 1 and cannot need any other low.

Let C(r) be the reached lows. Unless two members of {r} ∪ C(r)
conflict, choose them, the remaining highs, and v. There is no
conflict by closure. Every triple is covered, so this is a colouring.
Unused rays can all receive 0. In particular with no untouched triple
at all, the highs always suffice.

## A sharp chain estimate

Write c(r) = 1/(1+|r|²), the squared cosine to v. If r fails, put
k = |C(r)|. Then k ≥ 2 and

    c(r) ≤ F(k) = h/(1+h),     h = cos(π/(k+1))^(k+1).

Choose a rooted tree of the projection steps reaching C(r).
For a conflicting pair take its last common ancestor z. The two
branches from z to the pair use m ≤ k steps altogether, allowing
one empty branch. If the projection angles on the branches are
α₁,…,αₘ, the endpoint lengths multiply to |z|² ∏ cos αᵢ.
Write their mutual angle as π−β. Conflict means

    1 = |z|² cos β ∏ cos αᵢ.

All angles in the product are in [0,π/2). The triangle inequality
on the circle gives β + Σ αᵢ ≥ π. This requires m ≥ 2. Pad the list
with zeroes to k+1 terms. Concavity of log cos gives the bound since
|z| ≤ |r|. For one root the estimate is attained. Start with |r|² = 1/h
and split the k steps into two branches with step counts differing
by at most one. Turn by π/(k+1) at every projection on one branch
and by its negative on the other. All resulting planar lengths are ≥ 1 and the endpoints
conflict. Distinct step lines give distinct touched pairs.

## Early steps cannot merge

Two roots r,s from the untouched triple have r·s = −1. When all
three roots fail, no two can reach the same low directly. Otherwise
they are both orthogonal to the opposite high, which is then the
third ray of the untouched triple. But a high has squared cosine
≥ 1/2, contrary to the chain bound for the third root.

Here is a quantitative version. If the two root lengths are bounded
respectively by A,B in either order, with A = 1.51 and B = 1.44,
a two-step projection from one and a one-step projection from
the other cannot reach the same low. Indeed two steps from length
≤ A to length ≥ 1 turn by at most 2 acos(1/√A) by concavity of
log cos. One from length ≤ B turns by at most acos(1/B).
The sum is strictly below acos(−1/(AB)), the least possible
separation. Taking cosines reduces this to

    (3−A)² > 4(A−1)(B²−1),

which also holds with A,B interchanged. The sum is below π as each
individual bound is below π/2. Trivial steps are allowed.

## The first three lows

Suppose there are at most eight touched triples. Pad the end of the
list of lows with dummy entries up to eight, never reached. Order
the three roots by squared cosine a ≥ b ≥ c. They sum to 1. All three
fail. The increasing function F (pad with a zero angle) satisfies

    F(5) < .297,   F(6) < .3253,   F(7) < .347,   F(8) < .364.

Thus a ≥ 1/3 requires at least seven reached lows.

* If a > F(7), the first root reaches all eight. If b > F(6),
  the second reaches at least seven and hence one of the first two.
  At its first reached low it arrives directly while the first root
  arrives in at most two steps. Both lengths are < 1.51 and the
  first is < 1.44, impossible by the merge bound. Here b > .325
  follows from F(6) > .325. Otherwise b ≤ .3253 and c > .3107.
  Both latter roots therefore need at least six lows, hence a first
  arrival among the first three. Neither can first arrive in position
  one or two by comparison with the first root. Both would arrive
  directly at position three, impossible.
* If a ≤ F(7), then b ≥ (1−a)/2 > .3265 and c ≥ 1−2a > .306.
  Both first roots need seven or more lows and have lengths < 1.44.
  Each must reach one of the first two positions. They cannot share
  either position, since at a first shared position among these two
  at least one arrives directly (they cannot both use the earlier
  position). Thus each misses one and must reach position three,
  taking at most two steps. The third root needs six or more lows
  and has length < 1.51. At its first arrival among the first three
  it would meet one of the first roots in at most two steps, again
  impossible.

This proves the claim. A possible next test for several untouched
triples is to close from every possible root separately and retain
only nonconflicting closures. Two retained roots are compatible with
all touched triples exactly when the union of the roots and their
closures is conflict-free. This gives a finite problem on the
untouched choices with geometric restrictions on shared prefixes.
