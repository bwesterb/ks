# Nine bases need twenty active rays to forbid a selection

Fix X in real dimension three and call rays other than X
nonorthogonal to X **active**. Rays in X⊥ are horizontal.

**Theorem, computer-assisted.** On at most nineteen active
rays we can meet every geometric orthogonal triple and
any specified list of orthogonal pairs spanning X, by a
pairwise nonorthogonal selection, provided there are at most
**nine** requirements in total.

In particular let U be the union of nine geometric bases, with
no further geometric bases there. Require all perpendicular
pairs. To prevent selecting an external X we need

    |U| ≥ max(23, 20+h),

where h counts horizontal rays in U. Thus giving a whole
plane zero is possible on 23 covered rays if the plane
contains at least four of them. The 23 bound is
[056bz](../base-types/056bz-nine-on-twenty-two.md).
For the other bound, delete the h horizontal rays. Each
basis losing a slot becomes a pair requirement, since two
horizontal slots would force X into U. All active triples
are counted. The theorem supplies the desired selection if
fewer than twenty rays remain. If the normal X of the plane
is itself in U, selecting it leaves at most eight bases,
so [027c](../zero-arcs/027c-nine-required.md) applies directly.

## 1. Proof

If necessary reduce the active set to a minimal obstruction
as in [091g §1](091g-ten-contexts-through-eighteen.md).
By [027c](../zero-arcs/027c-nine-required.md) nine
requirements are necessary, so every requirement survives.
By 091g the active size has to be nineteen, since the only
smaller obstruction through ten requirements uses ten.
Four or fewer specified pairs are covered by
[091m §3](091m-forced-zero-through-twenty-three.md) and
[091i](091i-three-pairs-on-nineteen.md). In fact every
graph left at depth 64 for four pairs has ten requirements.
At least three requirements are triples by
[056am](../base-types/056am-two-full-triples.md).
Only five and six specified pairs remain.

Use the search of 091g §§2–4 at nineteen active vertices
with nine requirements. As there, all required pairs form
a matching by uniqueness of the partner in a plane through
X. Minimise the extra active perpendicularities blocking
the transversals, retaining all triple edges and required
pairs. Use the same necessary conditions for contacts,
deletions, pair omission, signs and squared cosines.
Distinct pairs may have the same normal.

The full adjacency comparison during the cover search uses
171 bits, fitting in the same three words. The auxiliary
arrays now allow 28 vertices. After the first geometry
tests group by full adjacency as in 091m, then apply
the squared-cosine intervals at depth 64 directly.

| Pairs | Bare graphs | Nodes | Minimal covers | Passing deletions | First survivors | Grouped | Depth 64 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 28 | 2,189,746,390 | 31,923,560 | 31,068,444 | 37 | 34 | 0 |
| 6 | 8 | 1,125,223,845 | 6,282,343 | 6,230,073 | 8 | 8 | 0 |

Run [nine_nineteen.py](nine_nineteen.py) with assertions
and a C++20 compiler.

    python3 -B nine_nineteen.py

The optional argument --logs FILE5 FILE6 accepts the
two complete search logs in increasing pair-count order.

## 2. A restriction on private rays near a high ray

In any real KS family impose every geometric constraint.
Let r(X) count bases at a member X and d(X) all perpendicular
neighbours. Assume exactly ten bases miss X. A private ray
occurs in a single basis. An extra neighbour is a
perpendicular neighbour outside the bases of the ray.

Mark each basis outside X containing a private ray whose
**only extra neighbour lies in X⊥**. There is at most
one marked basis. If a basis B is marked and p of its
slots are private, then

    d(X) + p ≤ N−21.                                              (1)

More precisely, if h horizontal rays occur in the union
of the other nine bases away from X, then

    N ≥ 1 + d(X) + p + max(20,23−h).                             (2)

To see this, a marking ray z cannot be horizontal. If it
were, its extra pair with its horizontal neighbour would
form a basis with X. As z is active, it has at most one
horizontal neighbour by uniqueness of the common normal
to z and X. Thus its entire basis is active.

Choose one such z per marked basis. They are mutually
nonorthogonal, since they are private and their only
extra neighbours are horizontal. We can drop these bases
when trying to select X. If any dropped basis is missed
on restoration, choose its z. Its mates have not been
chosen, and its extra neighbour is zero. In particular
dropping two bases is impossible by 027c.

After one drop the union U of the nine remaining bases
away from X has precisely those geometric bases, since
B lost a private slot and X is absent. It must still
forbid X. It contains at most N−1−d(X)−p active rays.
The two bounds on |U| prove (2).

For instance, on 29 rays, if X lies in four out of
fourteen bases, d(X) ≥ 8. No mark is possible. Consequently
**every private ray in a basis missing X that has an extra
neighbour in X⊥ needs a second extra neighbour**. On 30
rays with the same basis counts a mark requires d(X) = 8,
at least three horizontal rays in U, and two repeated
slots of B.

The same counting applies after following arrows backwards
as in [056bh](../base-types/056bh-cubic-arrows.md). More
generally suppose a nonempty family of bases away from X
is deleted, each losing a private active slot that can be
used to restore that basis whenever it is missed. If nine
bases remain away from X and the restoration works with
X selected, replace p in (1),(2) by the **total number of
active rays absent from their union**, including any shared
ray lost when all its bases were deleted. The initial number
of bases away from X can then be greater than ten.
