# Base costs for every one- and two-terminal type

A type records **all** bit strings extending to a colouring, as in
[057](057-implication-and-equality.md). The terminals are distinct
real rays in dimension three. Swap the two coordinates of any row
to obtain its transpose.

Two counts of bases matter. A **listed** family imposes all
perpendicularities and requires a one in each listed orthogonal
triple. A **full** family requires this in every geometric triple.
The minimum listed cost can be smaller. The lower endpoints apply
to both conventions and include the computer-assisted results of
[027c](../zero-arcs/027c-nine-required.md) and
[036](../frame-average/036-ten-bases-always-colour.md).

## 1. Table

An interval gives a proved lower bound and an explicit upper
construction. Only single numbers are claimed sharp. In the last
column n and E count rays and perpendicular pairs **outside the
required triples** at the upper examples. When the examples
differ, the listed one comes first.

| Type | Geometry | Listed bases | Full bases | Examples with (n,E) |
|:---|:---|---:|---:|:---|
| ∅ on one or two rays | either | 11–13 | 11–16 | P13 (33,33), P16 (33,24) |
| {0,1} | one ray | 0 | 0 | (1,0) |
| {0} | one ray | 9–10 | 9–11 | P10 (29,28), J21 (21,8) |
| {1} | one ray | 10–14 | 10–14 | I25 (25,12) |
| {00,01,10,11} | nonorthogonal | 0 | 0 | (2,0) |
| {00,01,10} | perpendicular | 0 | 0 | (2,1) |
| {00,01,10} | nonorthogonal | **2** | **2** | 057 (8,5) |
| {00,01,11} | nonorthogonal | **3** | **3** | 057 (10,6) |
| {01,10,11} | nonorthogonal | 9–11 | 9–11 | J20 (20,5) |
| {00,11} | nonorthogonal | **6** | **6** | 057 (17,10) |
| {01,10} | perpendicular | 9–11 | 9–11 | K29 (29,28) |
| {01,10} | nonorthogonal | 9–12 | 9–12 | J23 (23,8) |
| {00,01} | either | 9–10 | 9–11 | P10 (29,28), J21 (21,8) |
| {01,11} | nonorthogonal | 10–14 | 10–14 | I25 (25,12) |
| {00} | perpendicular | 9–12 | 9–14 | P12 (32,32), I25 (25,12) |
| {00} | nonorthogonal | 9–12 | 9–12 | J25 (25,13) |
| {01} | perpendicular | 10–14 | 10–14 | I25 (25,12) |
| {01} | nonorthogonal | 10–14 | 10–15 | G32 (32,34), I29 (29,18) |
| {11} | nonorthogonal | 10–15 | 10–16 | G33 (33,33), I31 (31,19) |

A type containing 11 is impossible at a perpendicular pair.
No other geometry restriction is needed for occurrence in the
sense of the table. The precise angle matters for costs. See §3.
For {0} an alternative full example has 20 rays and 11 bases
by [051e](../connectivity/051e-integer-forced-zero.md) and
[028b](../active-audit/028b-context-search-and-rigidity.md).
The 20-ray upper example for forbidding 00 is sharp for rays by
[051c](../connectivity/051c-sharp-two-zeros.md).

## 2. Lower bounds and exact identities between costs

Write m for the number of required triples and r(x) for the number
through x. Replace an unmentioned ray by zero whenever possible.

* If x cannot receive one, then **m−r(x) ≥ 9** by 027c. Select x
  in the remaining triples and all dropped triples are met.
* To forbid 00 on x,y, try selecting their common perpendicular v,
  adjoining it if absent and imposing only the old triples. Thus
  **m−r(v) ≥ 9** too, setting r(v) = 0 for an absent ray. In
  particular if the pair occurs together in a required triple,
  forbidding 00 costs at least ten. The same proof applies to
  forbidding all zeros on any subset of a plane.
* A forced one u must occur in a triple, since otherwise it could
  be switched off. Every perpendicular h is forced zero. In
  particular every mate h in a triple gives **m ≥ 9+r(h) ≥ 10**.
  At ten, every neighbour of u occurs at most once.
* If 10 is forbidden on x,y then m−r(x) ≥ 3 by 057. If 11 is
  forbidden on nonorthogonal terminals then m−r(x)−r(y) ≥ 2
  by the same note.

These implications, together with the equality theorem of 057,
give all the lower entries.

Here are two exact links for **listed** costs. Let Z be the
minimum cost of forcing zero, F that of forcing one, and K that
of an uncolourable family.

1. Forbidding 00 at a pair occurring together in a required
   triple costs **Z+1**, even when both 10 and 01 must occur.
   The third ray v is forced to zero by the triples missing it.
   Conversely add a generic perpendicular pair in the plane
   perpendicular to a forced zero v and require its triple with
   v. The two new rays can avoid all old right angles except to
   v, so both choices occur.
2. The minimum cost of type {00} on a perpendicular pair is
   **min(F,K)−1**. Delete a triple at a forced one. Either mate
   being selected would meet the deleted triple, impossible.
   Likewise deleting a triple in a minimum uncolourable family
   leaves a colourable family forcing all its slots zero.
   Conversely adjoin the common perpendicular of two fixed
   perpendicular zeros if necessary, and require the triple.
   This either forces one or gives an uncolourable family.

The first identity also covers arbitrary forbidding of 00 at a
pair in a required triple, since K ≥ 11 and Z ≤ 10. For the
second, deleting the triple at a forced one does not remove any
required perpendicularity. This is the reason for distinguishing
listed from full costs.

There is an analogous ray count for the second identity. A pair
of perpendicular forced zeros needs at least **22 rays**. Otherwise
adjoining their common perpendicular and imposing every geometric
triple would contradict [037b](../prescribed/037b-forced-one.md)
on at most 22 rays. At most one extra ray is needed. The argument
also works if the original family had some unrequired triples.

## 3. Angular cost of forbidding 00

Let b(j) be an upper bound on the squared overlap of two rays
whose simultaneous selection is prevented by j triples. We can
use the table of [027h](../zero-arcs/027h-nine-context-cuts.md)
through j = 8 and 1 thereafter.

If 10 is forbidden on x,y, put p = |x·y| using unit vectors.
Then

    1−p² ≤ b(m−r(x)).                                         (1)

Indeed the normalised projection of x into the plane perpendicular
to y has squared overlap 1−p² with x. Selecting it and x would
give 10. It may be introduced as an auxiliary ray without requiring
new triples. If it coincides with x then x itself cannot be selected,
so the inequality still holds by 027c.

Suppose 00 is forbidden on x,y. For any required triple (x,a,c)
the two implications a ⇒ y and c ⇒ y apply. When neither mate
equals y, adding (1) for the two implications gives

    1+p² ≤ b(m−r(a)) + b(m−r(c)).                             (2)

This follows by summing squared projections of y in the triple.
If a mate is y, the earlier cost m ≥ 10 applies instead.

In particular, at m = 9 both terminals must occur since no one
is forced yet. No triple can contain both. In each terminal triple
at least one mate occurs **at most three** times since 2b(5) < 1.
Also r(a)+r(c) ≤ 8 by the two-term inequality of 027h. Each
summand in (2) is at most (1599/1600)². Thus the terminal angle
is greater than 2.8 degrees. If both mates occur at least twice,
replace that bound by (31/33)² in each summand, giving an angle
greater than 28 degrees.

## 4. Checking the examples

Run `python3 -B type_examples.py` here. The
[checker](type_examples.py) uses integers and quadratic rings,
tests all geometric perpendicularities and coincidences, and
checks existence separately for each boundary string. This last
step matters when a terminal is outside every required triple.
In particular it verifies the following constructions.

**P.** Use the Peres 33 rays as in
[round 26](../../notebook/26-what-a-base-does.md). Start with
all sixteen bases. P13 drops the three bases using an axis and
two face diagonals, retaining all perpendicularities. P12 deletes
one more base, leaving its three rays forced zero, and omits its
unused third ray. P10 instead retains only the ten P13 bases
missing one axis. That axis is forced zero.

**J.** Start from the first twenty integer rays of
[051e](../connectivity/051e-integer-forced-zero.md). Rays 17,18
cannot both be zero. Their common perpendicular 20, when adjoined,
is forced zero. Two ways to add a single triple give new types.
For a vector a and a known ray x the added triple is
a, a×x, a×(a×x).

* For J23 use J20, x = 17 and a = (13+√65,−5−√65,0).
  Selecting 17,18 would also select 4 by the triples
  (0,1,17), (2,3,18) and (0,2,4). The new slots are blocked in
  order by 4,17,18. The two remaining patterns occur.
* For J25 use J21 and add ray 21 = (5,−1,−9), perpendicular
  to 12 and 17. If selected this forces 18 by the boundary
  constraint and also 15. The checker verifies this implication
  directly. Take x = 18 and
  a = (19+√367,−7−√367,8+2√367). The three slots are blocked
  by 15,18,21. Thus 20 and 21 are both forced zero.

**K.** A subset of
[the 42-ray example](../../notebook/28-three-forced-ones.md#4-balanced-colourings-and-loose-bases)
gives the perpendicular exclusive-or relation. Number the
33 integer rays there from 0, omit 3,12,13,15,16,26,27, and add
one triple as above using x = 25 in the old numbering and
a = (−4+√31,−8+2√31,5). Its other two contacts are with 24
and 28. The marks are the old rays 0 and 14. They are
perpendicular and occur three times each. No required triple
contains both.

**I.** Use the [25 integer rays](../../experiments/forced-rays/always-1-on-25.txt)
forcing 16 to one. For I29 append

    (1,−1,3)   (0,3,−4)   (−5,−4,−3)   (−5,4,3).

The last three form one new triple. Selecting the first would
force 9 and 16, blocking the triple. Thus the first is forced
zero and is nonorthogonal to 16. For I31 append (0,−3,−1),
perpendicular to 16 and hence forced zero, then complete its
pair with (1,−1,3) by (10,1,−3). This last ray and 16 are both
forced one.

**G.** A separate example over ℚ(√5) in the checker uses a
subfamily of the 36-ray graph labelled r36-5 in the round 38
experiments. G32 uses fourteen required triples. Two further
geometric triples remain unrequired. It forces 19 to one and
the pair 4,10 to zero. The endpoints of that pair are
perpendicular. Requiring its completion (6,√5,1) gives a second
forced one with fifteen triples.

None of the open intervals in the table assumes a census of
possible geometric placements.
