# Three marks always repair through eleven geometric bases

**Theorem.** Take eleven distinct real bases in dimension
three, including all geometric bases on their union. Mark
at most three slots, marking all occurrences of any marked
ray. Some independent choice of unmarked rays meets at
least **ten** bases. There is no order bound.

Consequently any independent selection leaving eleven
geometric bases unhit extends to hit all but one if at
most three slots there are perpendicular to the selection.
The eleven include all geometric bases on their union,
since a hit basis contains a choice absent from that union.
For ten bases see [107zh](107zh-averaging-in-layers.md)
and for nine see [107zg](107zg-four-marks-repair.md).

## Proof

Fewer than three marks, or at most 29 available rays, are
covered by [107zo](107zo-one-doubled-ray.md). If the marked
rays lie in a plane, prescribe a normal to the plane by
[107zm](107zm-fifteen-bases-off-a-choice.md) and omit the
normal if external. This avoids all marks.

We are left with three distinct marked rays and thirty
distinct available rays. Thus we started with **eleven
disjoint bases**. By the geometric hypothesis there is no
orthogonal triple across three of them. At most 44 pairs
of bases have a perpendicular contact by
[057r](../frame-cliques/057r-ten-disjoint-bases.md). Each
contributes at most one perpendicular pair of rays.

Let m count perpendicular pairs among the thirty available
rays and c count the available rays in intact bases.
Each intact basis contributes three internal pairs and an
available pair contributes one. Thus

| Placement of marks | c | Upper bound on m |
|:---|---:|---:|
| One mark in each of three bases | 24 | 24+3+44 = 71 |
| Two marks together and one elsewhere | 27 | 27+1+44 = 72 |
| Three marks together | 30 | 30+36 = 66 |

The last row uses just the ten intact bases in 057r.

With L and γ of 107zo §1, the sum of winner probabilities
is at least

    30 L(2m/30) − (30−c)γ.

This is strictly above nine in every row. At m = 72 and
c = 24 the deficit is under 885 millionths. Decreasing m by
one gains over 5,246 millionths, and increasing c by three
gains over 2,382 millionths. Winners are independent and
each hits its own basis, finishing the proof.

The all-geometric assumption is needed here only to apply
the disjoint-frame contact bound at support thirty. If only
a sublist of geometric bases is required, failure with three
marks would therefore require eleven disjoint bases on 33
rays and an unlisted triple across them.
