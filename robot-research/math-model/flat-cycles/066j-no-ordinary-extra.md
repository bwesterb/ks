# All extra pairs have a private end on 29 rays at twelve bases

Consider 29 distinct real rays in dimension three, covered by exactly
twelve geometric bases. Impose every perpendicular pair and basis.

**Theorem, computer-assisted.** If the system is uncolourable, the
seven rays occurring twice have **no perpendicularities except
within their bases**.

In particular, join two bases when they share a ray. Every matching
in this graph selects a mutually nonorthogonal set of shared rays,
hitting twice as many bases as its size. This gives a way to start
a colouring with no risk of a conflict among those selections.
Extending to the remaining bases is still a constraint.

## 1. The last case of an extra pair

The family is ray-critical and flat by
[066f §1](066f-three-interior-edges.md). A ray occurs once
(private) or twice (ordinary). Call a perpendicularity outside
the bases an extra pair. Suppose it joins ordinary rays x,y.
By [066i](066i-ordinary-extra-matching.md) both have k = 3,
where k counts bases missing the ray but containing one of
its neighbours.

Use the frame x,y,z of [066g](066g-high-ordinary-pair.md),
where z is missing. In the planes H₁,H₂ normal to x,y there
are two perpendicular pairs apiece coming from the four bases
through the axes. Among the eight further bases there is exactly
one side on each of H₁,H₂, since k = 3. There are at most two
sides on H₃ since the four distinct interior triple words are
required. Each of the first two sides can use an existing pair
member or a free normal. In H₃ use free normals only. Two sides
there may have the same normal.

## 2. Two perpendicular normals at the missing axis

Use [066i §2](066i-ordinary-extra-matching.md) throughout, with
one additional case. When the two normals in H₃ are distinct,
they are private and may themselves be perpendicular. This
requires opposite signs. For each such sign pattern test both
possibilities. In the perpendicular case add the extra pair
before the search and use these two normals as a paired group
for projections and comparisons of coordinate ratios.

For the projection test only, adjoin z at zero. The new bases
are xyz and, in the perpendicular case, the two normals with z.
Both are touched. This preserves the untouched list, and a
colouring of the enlarged family with z at zero would restrict
to the original family. Thus
[051l](../connectivity/051l-quadrant-switches.md) applies.
The preliminary bound of 4−s₃ on ordinary interior occurrences
in a side at either of these two distinct normals is automatic,
since s₃ = 2 and a side has two interiors. For a repeated normal
there is no perpendicular partner and the original bound applies
to the two sides together.

In all other tests z stays absent. In particular there are twelve
required bases and the paired normals in H₃, when perpendicular,
are an extra pair. The extra pair tests use 066g, without assuming
the present conclusion.

## 3. Verification

Run [ordinary_link.py](ordinary_link.py) here with assertions
and a C++20 compiler supporting the GNU vector extension.

    python3 -B ordinary_link.py small

The table counts records after the initial triangle and square
tests, before inserting the optional pair in H₃. Type 12 is an
additional copy with that pair required, inserted during solver
initialisation. The other records have type 11.

| Sides on H₃ | Type 11 | Type 12 |
|---:|---:|---:|
| 0 | 494,033 | 0 |
| 1 | 498,113 | 0 |
| 2 | 143,462 | 63,209 |

All **1,198,817** records closed in **317,190,505** search nodes
with **6,418,040,825** generated rows and zero unresolved leaves.
Together with 066i this excludes every extra pair between ordinary
rays, at any total number of perpendicular pairs.
