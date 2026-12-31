# The two extreme eights allow every prescribed ray

**Theorem, computer-assisted.** Suppose eight distinct real
orthonormal bases in dimension three have 26 distinct contacts
across disjoint bases. Require also all three transverse bases
on their rays. Add one arbitrary basis F and prescribe **any**
ray v at one, even externally. There is a selection meeting
every required basis exactly once and avoiding every perpendicular
pair.

In particular, nine listed bases forbidding v at one cannot
contain eight with 26 distinct contacts. This is the counterpart
of [056bp28](056bp28-prescribe-after-two.md) for the two
arrangements of [056bp29](056bp29-two-extreme-eights.md).
Neither the theorem nor this consequence makes any assumption
on the total number of rays.

A second consequence is that twelve geometric bases containing
either arrangement permit both values at every covered ray.
To realize zero one can prescribe a mate at one.

## The palette and one deletion

Call the 24 old rays A. Enumerate the selections of one per
old basis, enforcing all old perpendicularities and three
transverse bases. For any ray p write S(p) for its old
perpendiculars. With pole mark t = S(v), keep exactly those
selections avoiding t. There is at least one for every t.
Indeed all possible marks are covered by the empty set, the
24 singletons and the supports of common normals to old pairs.
A mark with at least two members determines its ray uniquely.

The retained selections permit adjoining v. They already select
it if old. If F contains v we are done, so assume at most one
slot of F is perpendicular to v. A slot of F is available when
its support misses the selection. If the slot is old, availability
already means selection, since its old mates are both avoided.
Thus we need an available slot after deleting at most one
perpendicular to v.

## Enumerating F

Suppose first a slot p of F has at least two old perpendiculars.
If a second slot is perpendicular to some old q distinct from p,
the second slot must be the common perpendicular of p,q and the
third is determined too. Try all such fixed bases F. For every
mark t some retained selection has an available slot. When a
single deletion could destroy this for the entire palette,
the check finds |t| ≥ 2 and the deleted slot is **not**
perpendicular to its determined v.

If no such q exists and p is new, the other two slots have
empty support. At least one survives deletion. If p is old,
the other two slots have support {p}. A selection using p
resolves F, and otherwise both other slots are available
before deletion.

Suppose now all supports have size at most one. All slots
of F are new since each old ray has two old mates. The
nonempty supports are distinct singletons on pairwise
nonperpendicular targets. Indeed a target repeated on two
slots would be the third slot itself. If x ⟂ a and y ⟂ b
at distinct slots and a ⟂ b, then x,b are both perpendicular
to a,y. Since y is new this forces x = b.

Test loss of all available slots in two ways.

* Without deletion, each of the three slots needs an old
  target. Try each compatible triple of distinct targets.
* With one effective deletion, the other two slots need old
  targets a,b. Try each compatible pair. The check finds
  |t| ≥ 2 for every possible obstruction. The third target
  must then be v. If v equals either of a,b then F contains
  v. If v is perpendicular to a or b, the preceding argument
  would make the deleted slot old, since F does not contain v.

For either test call the resulting three unit targets a,b,c
and put X,Y,Z equal to their absolute pairwise dot products.
Every surviving case violates the necessary inequality
of [056bp28 §3](056bp28-prescribe-after-two.md)

    X² + Y² + Z² + 2XYZ ≤ 1.

Writing the targets in the proposed basis as (0,u,v),
(w,0,x),(y,z,0), the difference 1−X²−Y²−Z² equals
u²x²y²+v²w²z², at least 2XYZ. Multiplying the inequality
by the product of the three squared norms lets the checker
use only integers in the diagonal metrics of 056bp29.

## Reproduction

Run `python3 -B eight_prescribed.py` in this directory.
[The checker](eight_prescribed.py) imports the two arrangements
from [eight_extreme.py](eight_extreme.py). The final two rows
count obstructions before testing the target geometry.

| Count | A | B |
|---|---:|---:|
| Old selections | 38 | 36 |
| Mark sets | 142 | 144 |
| Least retained selections | 2 | 3 |
| Fixed bases tried | 1300 | 1373 |
| Effective deletions tested on fixed bases | 1543 | 1020 |
| Three singletons, no deletion | 10 | 5 |
| Two singletons, one deletion | 27 | 13 |
