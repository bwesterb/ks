# At most one cubic ray points to each private mate

**Theorem, computer-assisted.** Use any list of bases and
perpendicular pairs on 24 distinct real rays in dimension
three, including the three pairs from each listed basis.
Suppose u cannot receive zero. Fix a listed basis (u,y,w)
and suppose y occurs in no other listed basis. Then y is
the sole neighbour outside the basis for **at most one**
ray occurring in a single listed basis other than (u,y,w).

Combining this with [057zzj](057zzj-private-mate-contacts.md),
each applicable mate admits at most one such incoming cubic
ray, and the two other slots of that ray's basis must both
be shared. These conclusions apply in particular to the
reduced lists described in §4 of 057zzj.

## Deleting the two sources

Suppose x₁,x₂ are two such rays and write their respective
bases as (xᵢ,aᵢ,bᵢ). Each is disjoint from (u,y,w). Indeed
another common slot could only be u or w, in which case
xᵢ is the remaining slot by uniqueness of the common
perpendicular. The two bases are also disjoint from each
other, since x₁,x₂ already have y as common perpendicular
and no slot of either basis can be y.

Delete y,x₁,x₂. On the remaining 21 rays w is a forced
zero. Otherwise a colouring selecting w gives u zero, and
we could restore y at zero and xᵢ at one precisely when
aᵢ,bᵢ are both zero. This also proves w is forced zero
when using all geometric constraints on the 21 rays.

By [056bl](../base-types/056bl-forced-zero.md), the 21
rays contain one of the rigid systems A,B,P with pole w.
Here A and B have 21 rays and P denotes the original
twenty pointed rays of
[028b](../active-audit/028b-context-search-and-rigidity.md).
In all cases u belongs to this system. Indeed in P the
pole already has four perpendicular neighbours there,
and y is a fifth. Its geometric degree on 24 rays is at
most five by [037](../prescribed/037-horizontal-choice.md).

## Checking the uncompleted edges

At least one of the two disjoint pairs aᵢ,bᵢ lies entirely
in the rigid system, since at most one of the 21 remaining
rays is outside it. This pair is an edge with no common
perpendicular in the system, because that perpendicular
is xᵢ. It avoids u,w. We would therefore have an edge a,b
of this description satisfying

    (a × b) ⟂ (u × w).

No such edge exists. Run `python3 -B pair_blockers.py`
from this directory. The [check](pair_blockers.py) uses
the exact perpendicular and dot products from
[057zzj](private_anchor.py), with the twenty-ray restriction
in case P. The last column counts all eligible edges for
each u before the displayed test. None pass it.

| System | Choices of u in order | Edges checked |
|:---|:---|:---|
| A | 17, 18, 19 | 5, 5, 4 |
| B | 17, 18, 19 | 5, 5, 5 |
| P | 8, 10, 15, 18 | 1, 1, 1, 1 |
