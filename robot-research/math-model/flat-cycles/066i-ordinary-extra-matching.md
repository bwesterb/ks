# Every extra pair of ordinary rays has small ends

Consider 29 distinct real rays in dimension three, covered by
exactly twelve geometric bases. Impose all right angles and bases,
and suppose the system is uncolourable. By
[066f, §1](066f-three-interior-edges.md) the family is ray-critical
and flat. Seven ordinary rays belong to two bases each. The rest
are private, belonging to one.

**Theorem, computer-assisted.** All extra pairs between ordinary
rays form a matching. At each end x exactly one of these holds.

* There is one ordinary mate and no other extra neighbour.
* There is no ordinary mate and just one other extra neighbour,
  which is private.

This extends [066g](066g-high-ordinary-pair.md) to ends with no
ordinary mates. Two rays are mates if in a common basis and an
extra pair if perpendicular without a common basis.

## 1. The count at the ends

Write z(x) for the number of ordinary mates, m(x) for the number
of extra neighbours and q(x) for the number of ordinary extra
neighbours. Put k = z+m+q. It counts bases containing a neighbour
but missing x. At an ordinary ray k ≤ 4 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
At z = 0 we have m ≥ 2 by
[066e, §1](066e-ordinary-comparison.md).

Let x,y be an ordinary extra pair. Thus q ≥ 1 and k ≥ 3 at each
end, with equality in the latter giving exactly the alternatives
stated. If both have z positive, 066g applies. Suppose one has
z = 0 and k(x)+k(y) ≥ 7.

Use the frame from 066g, with the absent common perpendicular
as third axis. Away from the four bases through x,y we have eight
bases. Each is a side with one normal lying in the plane Hᵢ
perpendicular to axis i and two interior rays, or an interior
triple. Let sᵢ be the number of sides at plane i. As in 066g,

    k(x) = 2+s₁,     k(y) = 2+s₂.

The four projective octant words must all occur among the
interior triples. The frame is unlisted. Thus, possibly swapping
the two ends, the only possibilities are the three rows below.

## 2. A further possibility for repeated rays

Unlike 066g, a plane ray not in the four bases at x,y may
occur on two sides. In each plane call a normal paired if it
belongs to one of the four existing pairs in those bases.
Otherwise call it free. At H₃ there is at most one side.

Let h be the number of sides on paired normals and let f be the
number of free normals used twice. Then there are exactly
**5−h−f ordinary interior rays**. Indeed the remaining ordinary
rays are x,y, the h paired normals used again, and the f repeated
free normals. On at least one of H₁,H₂ no paired normal is used
on a side since one end has z = 0.

Use [056av, §§2–3](../base-types/056av-ordinary-interiors.md),
with the frame adjustments in 066g. Repeated free normals
have the same sign on their two sides. A repeated normal in Hᵢ
may use at most 4−sᵢ ordinary interior occurrences on its sides
combined. Each of these interiors occurs again in an untouched
basis, since two sides in the same plane cannot share an
interior. The untouched count is 8−sᵢ, so this is the unpaired
bound of [051l](../connectivity/051l-quadrant-switches.md).
The adjustment at the missing axis in 066g is unchanged.

At every ordinary ray with z = 0 reserve a minimum of two extra
neighbours. Also use 066g on any other ordinary extra pair with
both z values positive. This part only invokes the earlier case.
Forbid k > 3 at either end for as long as such a pair is present.

## 3. Verification

| (s₁,s₂,s₃) | Forms after the initial triangle and square tests |
|---|---:|
| (1,2,0) | 606,496 |
| (1,2,1) | 334,433 |
| (2,2,0) | 104,378 |
| Total | 1,045,307 |

Run [ordinary_link.py](ordinary_link.py) here, with assertions
and a C++20 compiler supporting the GNU vector extension.

    python3 -B ordinary_link.py large

The search produced 5,327,356,677 rows in 133,083,469 nodes
and no unresolved leaves. It uses no global lower bound on
extra pairs. The records alone can be emitted with `--emit`.
The driver's separate `small` calculation is unnecessary here.
