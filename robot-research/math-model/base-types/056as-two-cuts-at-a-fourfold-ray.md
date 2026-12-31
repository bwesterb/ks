# Two cuts at a fourfold ray with thirteen bases

Take a ray-critical uncolourable family of at most thirty distinct
real rays in dimension three. Require all perpendicular pairs and
all thirteen geometric bases. Suppose X occurs in four bases.
A **cut** is a base among the other nine containing a ray h
perpendicular to X. The other two slots in that base are active,
meaning distinct from and nonorthogonal to X.

**Theorem, computer-assisted.** There must be **at least three
cuts** at X. Thus at most six bases avoid X and every neighbour
of X.

Here is a short reduction. If there are only two cuts, a second
ray W occurs in three bases. The common perpendicular H of X
and W need not be present. Even then the six bases avoiding X
and W must also avoid H and **every ray in the plane of X and W**.
In a coordinate frame using X and H two of the three side counts
are thereby determined.

## 1. Finding W

A mate of a ray is a neighbour in a common base. All other
neighbours are extra. Use r for multiplicity, T = 13 and

    k(v) = Σ_{mates u} (r(u)−1) + Σ_{extra neighbours u} r(u).

The number t(v) of bases avoiding v and every neighbour is
T−r(v)−k(v). Suppose k(X) ≤ 2. There must be two cuts with
different h. Otherwise assign the sole h zero where applicable
on the nine bases missing X by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
Give all other neighbours of X zero and select X. Thus k(X) = 2.
Each h occurs once among the nine and possibly once as a mate of X.

Every ray occurs in a base by criticality. Write N for the order
and e for the number of extra neighbours of X. These e rays are
among the two h. The nine bases missing X contain exactly

    N−9−e active rays and two other rays.

They forbid selecting X and there is no further geometric base
on their union. By [056bm](056bm-external-zero.md) they cover at
least 22 rays. Thus (N,e) is one of (29,0), (30,0), (30,1).

There are 25 active slots and at most 21 active rays. By
[056ar](056ar-transferring-nine-bases.md) some active W has
multiplicity at least three. By
[057zg](../azimuth-order/057zg-two-ray-multiplicities.md)
all rays other than X occur at most three times. Fix any such W.

## 2. The common perpendicular

Put H perpendicular to X and W. It occurs at most twice, by §1,
so [057zg](../azimuth-order/057zg-two-ray-multiplicities.md)
gives t(H) ≥ 6 even if H is external. All seven bases through X
or W are touched. This proves the reduction stated above.

Use axes X, A, H in order, and call their perpendicular planes
1,2,3. Write D for the third ray in a base through H and W when
it exists. A private ray occurs once. The cases are exhaustive.

| Case | Relation of H to X | Relation of H to W | Other axes present | Additional facts |
|:---|:---|:---|:---|:---|
| 0 | absent | absent | none | |
| 1 | mate | extra | A,H | H,A private |
| 2 | mate | mate | A,H | A,D private |
| 3 | extra | mate | H | H,D private, e = 1 |

If H is present then it belongs to a base through X or W.
The mate contributions of these two rays to r(H)+k(H),
including their own occurrences of H, are 4 and 3. If one
is extra, it contributes its entire multiplicity instead.
Thus r(H)+k(H) = 7 already, giving the private mates in the
table and excluding all further extras at H.
A occurs exactly when H and X are mates, since X,A,H would
then be a geometric base. Conversely an A without H would
have to occur in a base through X or W, since it is in their
plane. It can occur in neither. It is not perpendicular to W,
and a base through X and A contains H.

In each case an axis has t ≥ 6. This also follows for the
possibly external A from 057zg. More generally

    r(v)+k(v) ≤ 7   for every ray v.                               (1)

For r ≤ 2 use 057zg, for X use §1. For active v use
[056y (1)](056y-the-cost-of-a-common-mate.md) with the other
ray X. Indeed r(v)+k(v) ≤ 5+a, where a counts mate links to
their common perpendicular.

## 3. Initial forms

As in [056v](056v-two-nonorthogonal-high-stars.md) a non-axis
ray in a coordinate plane is called a plane normal. Any remaining
ray is interior. Bases avoiding the axes are either interior
triples or sides, consisting of a plane normal and two interiors.
Let sᵢ count sides in plane i. Here is the full list of parameters
before specifying octants or repeated interiors. Use a for the
number of distinct plane 2 normals.

| Case | Bases avoiding axes | s₁ | s₂ | s₃ | Interior triples | Distinct interiors |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 9 | 2 | 0 | 3 | 4 | N−10−e |
| 1 | 9 | 2 | j | 3 | 4−j | N−10−e−a |
| 2 | 8 | 1 | j | 2 | 5−j | N−11−e−a |
| 3 | 8 | 1 | j | 2 | 5−j | N−12−a |

* Plane 1 has four pairs of non-axis mates of X in cases 0,3
  and three pairs in cases 1,2. The sides of plane 1 are precisely
  the two cuts except where one is the base through H and W.
  There are e unpaired normals there in cases 0,1,2 and none in
  case 3. All plane 1 side normals are distinct.
* In plane 3 the only normal on sides is W by §2. There is also
  its mate D in cases 2,3.
* In cases 0,3 use the [frame lemma](../../notebook/23-sharper-rules.md).
  At least four interior triples are needed since the frame is
  unlisted. This forces s₂ = 0 in case 0 and **j = 0 or 1** in
  case 3. Even with A absent there can be a side in plane 2.
* In cases 1,2 we have **j = 1 or 2**. The private ray A needs
  an extra neighbour by criticality. Such neighbours give the
  sides of plane 2. In case 1 at least two interior triples
  are needed by Rule B since just one plane 3 normal is used.
  In case 2 each of planes 1 and 3 uses just one normal on
  sides, so at least three interior triples are needed. Also
  check Rule B if the two plane 2 normals coincide.

Use the octant words and sign test of
[056n §2](056n-two-threefold-rays.md). In cases 0,3 an octant
common to all interior words is impossible, so the weaker test
for listed frames remains safe. Fix the sides at W to have
word 03 by choice of coordinate signs. In plane 1 try all side
signs and, when there are two sides using paired normals, allow
the same pair only with opposite signs. At two sides in plane 2
the normals can coincide only with the same sign. Every other
side normal assignment is determined up to renaming.

In the table the total number of interior occurrences exceeds
the distinct count by

    p = 32−N+e−(s₂−a).

Identify sets of two or three occurrences in the same octant
with total saving p. Repeated occurrences cannot involve two
sides of one label since the common interior determines its
unique normal in that plane. Follow 056n in excluding impossible
squares, further triangles and multiple intersections. Reduce by
permutations of equivalent bases and changes of coordinate signs
preserving word 03 at W. Remember the signs and which plane 1
sides use the same pair, also whether a normal is unpaired. In
plane 2 remember whether two sides share a normal.

## 4. Perpendicular pairs on the remaining rays

The [checker](four_three.py) adapts
[double_pole.cpp](double_pole.cpp). Use
[056v §§4–6](056v-two-nonorthogonal-high-stars.md) with the
following parameters.

* Enforce (1), and k(u)+k(v) ≤ 9 on extra pairs by
  [Rule 2](../../notebook/22-colouring-rules.md). As there,
  use minimum degree three, one extra needed at a ray of
  multiplicity two with at most one shared mate, and the sum of
  degrees at most N−12 at each base. The last bound is
  [047f](../interior/047f-fourteen-interiors.md).
* Rule B counts interior triples at every base B by the
  expression 12 + Σ over x in B of (r(x)−1−k(x)), with the
  same bound over possible counts of distinct side normals.
  For the projection groups of 056n §3 use the actual untouched
  counts at all three axes. In particular any unpaired normal
  in plane 2 in case 3 is included despite A being absent.
* The rule on a private ray with just one extra neighbour uses
  X only as the high ray. Its target cannot be perpendicular to
  X. Indeed the private ray's base misses X in that case, since
  the two perpendicularities would otherwise give a triangle on
  an extra pair. Meet the other eight bases away from X with X
  selected by [027c](../zero-arcs/027c-nine-required.md), then
  restore the missing base by selecting the private ray if needed.

Here are three further local rules.

**The two cuts.** On a cut (h,v,w) we have r(v)+r(w) ≤ 4.
Indeed the contribution of X to k(h) is 5−r(h), and the
contribution of v,w is r(v)+r(w)−2. Apply (1). When the sum
equals four it uses the whole budget, so there is no further
contribution at h besides X,v,w. Thus

    r(u)+k(u) ≤ 6

at both endpoints u of such a cut. This holds also on every
active ray outside the cuts. Indeed in 056y the value seven
requires a common mate with X, hence a cut. Equality at u
would require a further contribution at that mate besides
X and the two active slots, impossible at sum four.

**Active counts.** From k(v) at an active vertex drop all
contributions of horizontal rays. The resulting k′ satisfies

    r(v)+k′(v) ≤ 5 + [v in a cut],
    k′(u)+k′(v) ≤ 8           on active extra pairs uv.

These are [056ar §1](056ar-transferring-nine-bases.md). The proofs
work with all active extra pairs retained, without minimality.

**Active blockers.** In each base containing an active v, some
active neighbour of v has an occurrence in a base disjoint from
that one by [056ac](056ac-directed-contacts.md). Unless an active
shared mate outside that base exists, require an active extra
neighbour at v.

Generate the further interior pairs and interior to normal
pairs. Use the same signed order comparisons, transversal rows,
minimum degree rows, static conflicts and branching as in 056v.
For ties among short rows, prefer those with entries in many
conflicts and relatively few rows. This affects only the order.

## 5. Reproduction

Run `python3 -B four_three.py` in this directory with assertions
and a C++20 compiler. The printed subcases also specify the
number of interior triples and p. Here the entries are summed
over those two indices.

| N | e | Case | Initial forms | Nodes | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 29 | 0 | 0 | 5,649 | 132,729 | 0 |
| 29 | 0 | 1 | 7,462 | 103,879 | 0 |
| 29 | 0 | 2 | 17,863 | 273,034 | 0 |
| 30 | 0 | 0 | 760 | 524,167 | 0 |
| 30 | 0 | 1 | 1,156 | 360,028 | 0 |
| 30 | 0 | 2 | 2,387 | 682,029 | 0 |
| 30 | 1 | 0 | 7,254 | 188,484 | 0 |
| 30 | 1 | 1 | 8,619 | 188,799 | 0 |
| 30 | 1 | 2 | 17,863 | 256,895 | 0 |
| 30 | 1 | 3 | 26,816 | 458,832 | 0 |
| | | **Total** | **95,829** | **3,168,876** | **0** |

This uses [row_priority.py](row_priority.py) to break ties and
the existing logarithmic order checker. No numerical fitting or
interval branch search is needed at this step.
